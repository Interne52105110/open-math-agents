import OMAStatements.S_mo_277367
import Mathlib

/-!
For a cyclic Hughes subgroup, take a generator and conjugate it by an outsider.
The geometric sum of the resulting exponents vanishes modulo the subgroup order.
For odd primes this contradicts divisibility by the prime squared. For two,
outsiders invert the subgroup and form a single coset, giving the dihedral model.
-/

open OMA.S_mo_277367 DihedralGroup Subgroup in
theorem OMA.solution : type_of% @OMA.S_mo_277367.main := by
  classical
  intro p G _ _ hp hG hnc
  have : Fact p.Prime := ⟨hp⟩
  let H := hughes G p
  have mem : ∀ g : G, orderOf g ≠ p → g ∈ H :=
    fun _ h => Subgroup.subset_closure h
  have out : ∀ g : G, g ∉ H → g ^ p = 1 := by
    intro g hg
    have e : orderOf g = p := Classical.byContradiction fun hn => hg (mem g hn)
    exact e ▸ pow_orderOf_eq_one g
  constructor
  · intro hc
    change IsCyclic H at hc
    by_cases he : ∀ g : G, g ^ p = 1
    · refine Or.inl ⟨he, eq_bot_iff.mpr ((Subgroup.closure_le _).mpr ?_)⟩
      intro g hg
      exact Subgroup.mem_bot.mpr (orderOf_eq_one_iff.mp
        ((Nat.dvd_prime hp).mp (orderOf_dvd_iff_pow_eq_one.mpr (he g)) |>.resolve_right hg))
    push Not at he
    obtain ⟨b, hb⟩ := he
    have bm := mem b (fun e => hb (e ▸ pow_orderOf_eq_one b))
    obtain ⟨m, hm⟩ := IsPGroup.iff_card.mp (hG.to_subgroup H)
    have hm2 : 2 ≤ m := by
      by_contra! h
      apply hb
      apply orderOf_dvd_iff_pow_eq_one.mp
      apply (H.orderOf_dvd_natCard bm).trans
      rw [hm]
      exact by simpa using pow_dvd_pow p (show m ≤ 1 by omega)
    have ex : ∃ x : G, x ∉ H := by
      by_contra! h
      obtain ⟨u,v,huv⟩ := hnc
      apply huv
      exact congrArg (fun z : H => (z : G))
        (mul_comm' (⟨u,h u⟩ : H) ⟨v,h v⟩)
    obtain ⟨x, hx⟩ := ex
    have om : ∀ y : G, y ∉ H → ∀ a ∈ H, a * y ∉ H := by
      intro y hy a ha h
      exact hy ((H.mul_mem_cancel_left ha).mp h)
    have hp2 : p = 2 := by
      by_contra hn
      obtain ⟨a, ha⟩ := IsCyclic.exists_generator (α := H)
      let A : G := a
      have oa : orderOf A = p ^ m := by
        exact (orderOf_injective H.subtype Subtype.coe_injective a).trans
          ((orderOf_eq_card_of_forall_mem_zpowers ha).trans hm)
      have hd : p ^ 2 ∣ orderOf A := oa.symm ▸ pow_dvd_pow p hm2
      have hne : orderOf A ≠ p := by
        intro e
        rw [e] at hd
        exact (not_le_of_gt (show p < p ^ 2 by nlinarith [hp.two_le])) (Nat.le_of_dvd hp.pos hd)
      let c := MulAut.conj x
      have ca := mem (c A) (by rw [c.orderOf_eq]; exact hne)
      obtain ⟨k,hk⟩ := ha ⟨c A,ca⟩
      have ck : c A = A ^ k := congrArg (fun z : H => (z : G)) hk.symm
      have step (n : ℕ) : (A * x) ^ n = A ^ (∑ i ∈ Finset.range n, k ^ i) * x ^ n := by
        induction n with
        | zero => simp
        | succ n ih =>
          let s := ∑ i ∈ Finset.range n, k ^ i
          have rel : x * A ^ s = A ^ (k * s) * x := by
            rw [zpow_mul, ← ck, ← map_zpow]
            simp [c, MulAut.conj_apply, mul_assoc]
          have recu : (∑ i ∈ Finset.range (n+1), k ^ i) = 1 + k * s := by
            dsimp [s]
            rw [Finset.sum_range_succ', Finset.mul_sum]
            simp [pow_succ', add_comm]
          rw [pow_succ', ih, recu, zpow_add, zpow_one, pow_succ' x]
          change A * x * (A ^ s * x ^ n) = _
          rw [mul_assoc, ← mul_assoc x, rel]
          simp only [mul_assoc]
      have hsum := step p
      rw [out _ (om x hx A a.property), out x hx, mul_one] at hsum
      have hs : (p : ℤ) ^ 2 ∣ ∑ i ∈ Finset.range p, k ^ i := by
        apply Dvd.dvd.trans _ (orderOf_dvd_iff_zpow_eq_one.mpr hsum.symm)
        exact_mod_cast hd
      have hk1 : (p : ℤ) ∣ k - 1 := by
        have h0 := dvd_trans (dvd_pow_self (p : ℤ) (by decide : 2 ≠ 0)) hs
        have h1 := dvd_mul_of_dvd_left h0 (k - 1)
        rw [geom_sum_mul] at h1
        rw [← ZMod.intCast_zmod_eq_zero_iff_dvd] at h1 ⊢
        simpa [ZMod.pow_card] using h1
      obtain ⟨d,hd'⟩ := hk1
      have ht := odd_sq_dvd_geom_sum₂_sub (1 : ℤ) d (hp.odd_of_ne_two hn)
      rw [show 1 + (p : ℤ) * d = k by linarith] at ht
      simp only [one_pow, mul_one] at ht
      have bad : p ^ 2 ∣ p := by exact_mod_cast (dvd_iff_dvd_of_dvd_sub ht).mp hs
      exact (not_le_of_gt (show p < p ^ 2 by nlinarith [hp.two_le])) (Nat.le_of_dvd hp.pos bad)
    subst p
    have sq (y : G) (hy : y ∉ H) : y * y = 1 := by simpa [sq] using out y hy
    have flip (y : G) (hy : y ∉ H) (a : G) (ha : a ∈ H) : a * y = y * a⁻¹ := by
      have h := sq _ (om y hy a ha)
      have e : y⁻¹ = y := inv_eq_of_mul_eq_one_right (sq y hy)
      exact (inv_eq_of_mul_eq_one_right h).symm.trans (by rw [mul_inv_rev, e])
    have cover (y : G) : x * y ∈ H ∨ y ∈ H := by
      by_cases hy : y ∈ H
      · exact Or.inr hy
      left
      by_contra hxy
      have h : b * (x * y) = x * y * b := by
        rw [← mul_assoc, flip x hx b bm, mul_assoc, flip y hy _ (H.inv_mem bm),
          inv_inv, mul_assoc]
      have e := (mul_left_cancel (h.symm.trans (flip _ hxy b bm)))
      exact hb (by rw [pow_two]; exact (congrArg (b * ·) e).trans (mul_inv_cancel b))
    have idx : H.index = 2 := Subgroup.index_eq_two_iff_exists_notMem_and'.mpr ⟨x,hx,cover⟩
    refine Or.inr ⟨rfl, ⟨m,hm2,?_⟩,idx⟩
    rw [← hm]
    let E := zmodCyclicMulEquiv hc
    let R : ZMod (Nat.card H) → G := fun i => E (Multiplicative.ofAdd i)
    have add (i j) : R (i+j) = R i * R j :=
      congrArg (fun z : H => (z : G)) (map_mul E (Multiplicative.ofAdd i) (Multiplicative.ofAdd j))
    have sub (j i) : R (j-i) = (R i)⁻¹ * R j := by
      rw [sub_eq_neg_add, add]
      exact congrArg (fun z : H => (z : G) * R j) (map_inv E (Multiplicative.ofAdd i))
    have fx (i) := flip x hx (R i) (E (Multiplicative.ofAdd i)).property
    let f : DihedralGroup (Nat.card H) → G
      | r i => R i
      | sr i => x * R i
    have mul (u v) : f (u*v) = f u * f v := by
      cases u <;> cases v <;> simp only [r_mul_r, sr_mul_r, r_mul_sr, sr_mul_sr, f, add, sub]
      · rw [← mul_assoc (R _) x, fx, mul_assoc]
      · rw [mul_assoc]
      · rw [mul_assoc, ← mul_assoc (R _) x, fx, mul_assoc, ← mul_assoc x x, sq x hx, one_mul]
    have sur (g : G) : ∃ i, f i = g := by
      rcases cover g with h | h
      · obtain ⟨i,hi⟩ := E.surjective ⟨x*g,h⟩
        refine ⟨sr i.toAdd, ?_⟩
        change x * (E i : G) = g
        rw [hi]
        exact (mul_assoc x x g).symm.trans (by rw [sq x hx, one_mul])
      · obtain ⟨i,hi⟩ := E.surjective ⟨g,h⟩
        exact ⟨r i.toAdd, congrArg (fun z : H => (z : G)) hi⟩
    have bij : Function.Bijective f := by
      refine (Nat.bijective_iff_surjective_and_card f).mpr ⟨sur,?_⟩
      rw [DihedralGroup.nat_card, ← idx, H.index_mul_card]
    exact ⟨(MulEquiv.mk (Equiv.ofBijective f bij) mul).symm⟩
  · rintro (⟨_,h⟩ | ⟨rfl,⟨m,_,⟨e⟩⟩,_⟩)
    · rw [h]
      infer_instance
    let a := e.symm (r 1)
    have le : hughes G 2 ≤ zpowers a := by
      apply (Subgroup.closure_le _).mpr
      intro g hg
      change orderOf g ≠ 2 at hg
      cases h : e g with
      | sr i => exact (hg (by rw [← e.orderOf_eq g, h, orderOf_sr])).elim
      | r i =>
        refine ⟨(i.val : ℤ), e.injective ?_⟩
        rw [map_zpow, show e a = r 1 from e.apply_symm_apply _, r_one_zpow, h]
        simp
    exact isCyclic_of_injective (Subgroup.inclusion le) (Subgroup.inclusion_injective le)
