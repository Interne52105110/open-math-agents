import OMAStatements.S_mo_53996
import Mathlib

/-!
A maximal mutually orthogonal set is its own orthogonal complement.
Sum the character of the pairing over that subgroup and the whole group
in both orders. For the arithmetic clause, take the squarefree part
and test each of its prime divisors by parity of the valuation.
-/

theorem OMA.solution : type_of% @OMA.S_mo_53996.main := by
  classical
  constructor
  · intro H _ _ N _ _ B alt nd
    have skew (x y : H) (h : B x y = 0) : B y x = 0 := by
      have e := alt (x + y)
      simpa [map_add, alt, h] using e
    let P : Set (Set H) := {s | ∀ x ∈ s, ∀ y ∈ s, B x y = 0}
    obtain ⟨s, hs, hmax⟩ := P.toFinite.exists_maximal ⟨∅, by simp [P]⟩
    change ∀ x ∈ s, ∀ y ∈ s, B x y = 0 at hs
    have mem (x : H) : x ∈ s ↔ ∀ y ∈ s, B x y = 0 := by
      refine ⟨hs x, fun hx => ?_⟩
      have hi : insert x s ∈ P := by
        rintro a (rfl | ha) b (rfl | hb)
        · exact alt _
        · exact hx _ hb
        · exact skew _ _ (hx _ ha)
        · exact hs _ ha _ hb
      exact hmax hi (Set.subset_insert x s) (Set.mem_insert x s)
    let L : AddSubgroup H :=
      { carrier := s
        zero_mem' := (mem 0).mpr (by simp)
        add_mem' := by
          intro a b ha hb
          exact (mem _).mpr fun y hy => by simp [hs a ha y hy, hs b hb y hy]
        neg_mem' := by
          intro a ha
          exact (mem _).mpr fun y hy => by simp [hs a ha y hy] }
    let χ : AddChar (ZMod N) ℂ := ZMod.stdAddChar
    have orth (G : Type _) [AddCommGroup G] [Fintype G] (f : G → ZMod N)
        (hf : ∀ a b, f (a + b) = f a + f b) (h : ¬ ∀ a, f a = 0) :
        ∑ a, χ (f a) = 0 := by
      obtain ⟨a, ha⟩ := not_forall.mp h
      have hn : χ (f a) ≠ 1 := fun e =>
        ha (ZMod.injective_stdAddChar (e.trans χ.map_zero_eq_one.symm))
      have he := Equiv.sum_comp (Equiv.addLeft a) (fun b => χ (f b))
      change ∑ b, χ (f (a + b)) = ∑ b, χ (f b) at he
      simp only [hf, AddChar.map_add_eq_mul, ← Finset.mul_sum] at he
      exact (mul_eq_zero.mp (show (χ (f a) - 1) * (∑ b, χ (f b)) = 0 by
        rw [sub_mul, one_mul, he, sub_self])).resolve_left (sub_ne_zero.mpr hn)
    have col (y : L) : ∑ x : H, χ (B x y) = if y = 0 then (Fintype.card H : ℂ) else 0 := by
      split
      · subst y
        simp
      · rename_i h
        apply orth H _ (by simp)
        exact fun e => h (Subtype.ext (nd y fun x => skew _ _ (e x)))
    have row (x : H) :
        ∑ y : L, χ (B x y) = if x ∈ L then (Fintype.card L : ℂ) else 0 := by
      split
      · rename_i h
        have he (y : L) := hs x h y y.property
        simp [he]
      · rename_i h
        apply orth L _ (by simp)
        exact fun e => h ((mem x).mpr fun y hy => e ⟨y, hy⟩)
    have count : (∑ x : H, if x ∈ L then (1 : ℂ) else 0) = Fintype.card L := by
      simp [Fintype.card_subtype]
    have he : (Fintype.card H : ℂ) = (Fintype.card L : ℂ) * Fintype.card L := by
      calc
        _ = ∑ y : L, ∑ x : H, χ (B x y) := by simp [col]
        _ = (∑ x : H, if x ∈ L then (1 : ℂ) else 0) * (Fintype.card L : ℂ) := by
          rw [Finset.sum_comm, Finset.sum_mul]
          apply Finset.sum_congr rfl
          intro x _
          rw [row]
          split <;> simp
        _ = _ := congrArg (fun z : ℂ => z * (Fintype.card L : ℂ)) count
    exact ⟨Fintype.card L, by exact_mod_cast he⟩
  · intro N d hN hd h
    obtain ⟨k, m, eq, hk⟩ := Nat.sq_mul_squarefree N
    have hm : m ≠ 0 := by
      intro e
      simp [e] at eq
      omega
    refine ⟨k, m, Nat.one_le_iff_ne_zero.mpr hk.ne_zero, Nat.one_le_iff_ne_zero.mpr hm,
      ?_, eq.symm.trans (mul_comm _ _)⟩
    have hd' : 2 * d ≠ 0 := by omega
    rw [← Nat.prod_primeFactors_of_squarefree hk, Nat.prod_primeFactors_dvd_iff hd']
    intro p hp
    obtain ⟨pr, dv, _⟩ := Nat.mem_primeFactors.mp hp
    refine Nat.mem_primeFactors.mpr ⟨pr, ?_, hd'⟩
    by_contra hn
    obtain ⟨a, ha⟩ := h p pr (by rintro rfl; exact hn (dvd_mul_right _ _))
      (fun e => hn (dvd_mul_of_dvd_right e _))
    have ev := congrArg (fun t : ℕ => t.factorization p) ha
    change (p ^ N.factorization p).factorization p = (a * a).factorization p at ev
    rw [Nat.factorization_pow_self pr, ← pow_two, Nat.factorization_pow, ← eq,
      Nat.factorization_mul (pow_ne_zero _ hm) hk.ne_zero, Nat.factorization_pow,
      Finsupp.add_apply, Nat.factorization_eq_one_of_squarefree hk pr dv] at ev
    simp only [Finsupp.smul_apply, smul_eq_mul] at ev
    omega
