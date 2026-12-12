import OMAStatements.S_mo_88900
import Mathlib

/-!
The inverse system of oriented cycles of length `2^k` (vertices and edges `ZMod (2^k)`, edge
`e : e → e + 1`, maps given by reduction mod `2^i`). The projective limit is a disjoint union of
lines indexed by the `2`-adic integers. Every function on its edges is a coboundary (choose a base
point in each orbit of the shift), so `H^1` of the limit is zero, while the direct limit of the
`H^1` of the cycles contains the nonzero class of the constant function `1`. For compact supports,
the direct limit is spanned by one class (on a cycle, any edge function differs from a multiple of
the constant `1` by a coboundary), whereas `H_c^1` of the limit contains two independent classes:
the Dirac edges at the threads `0` and `-1/3`, which lie on different lines (telescoping argument).
-/

open OMA.S_mo_88900 in
theorem OMA.solution : type_of% @OMA.S_mo_88900.main := by
  classical
  have hcomp : ∀ (i j k : ℕ) (hij : i ≤ j) (hjk : j ≤ k) (x : ZMod (2 ^ k)),
      ZMod.castHom (pow_dvd_pow 2 (le_trans hij hjk)) (ZMod (2 ^ i)) x =
        ZMod.castHom (pow_dvd_pow 2 hij) (ZMod (2 ^ i))
          (ZMod.castHom (pow_dvd_pow 2 hjk) (ZMod (2 ^ j)) x) :=
    fun i j k hij hjk x => RingHom.congr_fun (RingHom.ext_zmod
      (ZMod.castHom (pow_dvd_pow 2 (le_trans hij hjk)) (ZMod (2 ^ i)))
      ((ZMod.castHom (pow_dvd_pow 2 hij) (ZMod (2 ^ i))).comp
        (ZMod.castHom (pow_dvd_pow 2 hjk) (ZMod (2 ^ j))))) x
  have hid : ∀ (i : ℕ) (x : ZMod (2 ^ i)),
      ZMod.castHom (pow_dvd_pow 2 (le_refl i)) (ZMod (2 ^ i)) x = x :=
    fun i x => RingHom.congr_fun (RingHom.ext_zmod
      (ZMod.castHom (pow_dvd_pow 2 (le_refl i)) (ZMod (2 ^ i))) (RingHom.id _)) x
  have homext : ∀ (G H : OrientedGraph) (φ ψ : G.Hom H), (∀ v, φ.toV v = ψ.toV v) →
      (∀ e, φ.toE e = ψ.toE e) → φ = ψ := by
    rintro G H ⟨a, b, _, _⟩ ⟨c, d, _, _⟩ h1 h2
    obtain rfl : a = c := funext h1
    obtain rfl : b = d := funext h2
    rfl
  let S : InverseSystem :=
    { obj := fun k => ⟨ZMod (2 ^ k), ZMod (2 ^ k), fun e => e, fun e => e + 1⟩
      map := fun i j h => ⟨ZMod.castHom (pow_dvd_pow 2 h) (ZMod (2 ^ i)),
        ZMod.castHom (pow_dvd_pow 2 h) (ZMod (2 ^ i)), fun _ => rfl, fun e => by
          show ZMod.castHom (pow_dvd_pow 2 h) (ZMod (2 ^ i)) ((e : ZMod (2 ^ j)) + 1) =
            ZMod.castHom (pow_dvd_pow 2 h) (ZMod (2 ^ i)) e + 1
          rw [map_add, map_one]⟩
      map_id := fun i => homext _ _ _ _ (hid i) (hid i)
      map_comp := fun i j k hij hjk =>
        homext _ _ _ _ (hcomp i j k hij hjk) (hcomp i j k hij hjk) }
  have hfinV' : ∀ k, Finite (S.obj k).V := fun k => (inferInstance : Finite (ZMod (2 ^ k)))
  have hfinE' : ∀ k, Finite (S.obj k).E := fun k => (inferInstance : Finite (ZMod (2 ^ k)))
  have hloc' : ∀ k, (S.obj k).IsLocallyFinite := fun k => by
    intro v
    exact ⟨@Subtype.finite _ (hfinE' k) _, @Subtype.finite _ (hfinE' k) _⟩
  -- threads
  have hext : ∀ y y' : S.projLimit.V, (∀ k, (y.1 k : ZMod (2 ^ k)) = y'.1 k) → y = y' :=
    fun y y' h => Subtype.ext (funext h)
  obtain ⟨act, hact⟩ : ∃ act : S.projLimit.V → ℤ → S.projLimit.V, ∀ y m k,
      ((act y m).1 k : ZMod (2 ^ k)) = (y.1 k : ZMod (2 ^ k)) + (m : ZMod (2 ^ k)) :=
    ⟨fun y m => ⟨fun k => (y.1 k : ZMod (2 ^ k)) + (m : ZMod (2 ^ k)), fun i j h => by
        show ZMod.castHom (pow_dvd_pow 2 h) (ZMod (2 ^ i))
            ((y.1 j : ZMod (2 ^ j)) + (m : ZMod (2 ^ j))) =
          (y.1 i : ZMod (2 ^ i)) + (m : ZMod (2 ^ i))
        rw [map_add, map_intCast]
        congr 1
        exact y.2 i j h⟩, fun y m k => rfl⟩
  have act0 : ∀ y, act y 0 = y := fun y => hext _ _ fun k => by
    rw [hact, Int.cast_zero, add_zero]
  have actadd : ∀ y m m', act (act y m) m' = act y (m + m') := fun y m m' => hext _ _ fun k => by
    rw [hact, hact, hact, Int.cast_add, add_assoc]
  have hexte : ∀ a b : S.projLimit.E, (∀ k, (a.1 k : ZMod (2 ^ k)) = b.1 k) → a = b :=
    fun a b h => Subtype.ext (funext h)
  obtain ⟨cv, hcv⟩ : ∃ cv : S.projLimit.E → S.projLimit.V, ∀ e k,
      ((cv e).1 k : ZMod (2 ^ k)) = (e.1 k : ZMod (2 ^ k)) := ⟨fun e => ⟨e.1, e.2⟩, fun e k => rfl⟩
  obtain ⟨ce, hce⟩ : ∃ ce : S.projLimit.V → S.projLimit.E, ∀ y k,
      ((ce y).1 k : ZMod (2 ^ k)) = (y.1 k : ZMod (2 ^ k)) := ⟨fun y => ⟨y.1, y.2⟩, fun y k => rfl⟩
  have hcvce : ∀ y, cv (ce y) = y := fun y => hext _ _ fun k => by rw [hcv, hce]
  have hcecv : ∀ e, ce (cv e) = e := fun e => hexte _ _ fun k => by rw [hce, hcv]
  have hsrc : ∀ e : S.projLimit.E, S.projLimit.src e = cv e :=
    fun e => hext _ _ fun k => (hcv e k).symm
  have htgt : ∀ e : S.projLimit.E, S.projLimit.tgt e = act (cv e) 1 :=
    fun e => hext _ _ fun k => by
      have h1 := hact (cv e) 1 k
      rw [hcv, Int.cast_one] at h1
      exact h1.symm
  have hinj : ∀ (y : S.projLimit.V) (m m' : ℤ), act y m = act y m' → m = m' := by
    intro y m m' h
    have hk : ∀ k : ℕ, ((2 ^ k : ℕ) : ℤ) ∣ m' - m := by
      intro k
      have h1 := congrArg (fun w : S.projLimit.V => (w.1 k : ZMod (2 ^ k))) h
      simp only [hact] at h1
      exact (ZMod.intCast_eq_intCast_iff_dvd_sub m m' (2 ^ k)).mp (add_left_cancel h1)
    have h0 := Int.eq_zero_of_abs_lt_dvd (hk (m' - m).natAbs)
      (by rw [Int.abs_eq_natAbs]; exact_mod_cast Nat.lt_two_pow_self)
    omega
  have hXp : S.projLimit.IsLocallyFinite := by
    intro v
    refine ⟨@Finite.of_subsingleton _ ⟨fun a b => ?_⟩, @Finite.of_subsingleton _ ⟨fun a b => ?_⟩⟩
    · apply Subtype.ext
      apply hexte
      intro k
      exact congrArg (fun w : S.projLimit.V => (w.1 k : ZMod (2 ^ k))) (a.2.trans b.2.symm)
    · apply Subtype.ext
      apply hexte
      intro k
      have h2 : (a.1.1 k : ZMod (2 ^ k)) + 1 = (b.1.1 k : ZMod (2 ^ k)) + 1 :=
        congrArg (fun w : S.projLimit.V => (w.1 k : ZMod (2 ^ k))) (a.2.trans b.2.symm)
      exact add_right_cancel h2
  -- integer antiderivatives
  have antider : ∀ h : ℤ → ℂ, ∃ F : ℤ → ℂ, ∀ m, F (m + 1) - F m = h m := by
    intro h
    refine ⟨fun m => ∑ k ∈ Finset.range m.toNat, h k -
      ∑ k ∈ Finset.range (-m).toNat, h (-(k : ℤ) - 1), fun m => ?_⟩
    rcases le_or_gt 0 m with hm | hm
    · have e1 : (m + 1).toNat = m.toNat + 1 := by omega
      have e2 : (-(m + 1)).toNat = 0 := by omega
      have e3 : (-m).toNat = 0 := by omega
      have e4 : ((m.toNat : ℕ) : ℤ) = m := by omega
      simp only [e1, e2, e3, Finset.sum_range_succ, Finset.sum_range_zero, e4]
      ring
    · have e1 : (m + 1).toNat = 0 := by omega
      have e2 : m.toNat = 0 := by omega
      have e3 : (-m).toNat = (-(m + 1)).toNat + 1 := by omega
      have e4 : -(((-(m + 1)).toNat : ℕ) : ℤ) - 1 = m := by omega
      simp only [e1, e2, e3, Finset.sum_range_succ, Finset.sum_range_zero, e4]
      ring
  -- every edge function on the limit is a coboundary
  have hpot : ∀ g : S.projLimit.E → ℂ, g ∈ LinearMap.range (coboundary S.projLimit) := by
    intro g
    let r : Setoid S.projLimit.V := ⟨fun y y' => ∃ m : ℤ, y' = act y m,
      ⟨fun y => ⟨0, (act0 y).symm⟩, fun ⟨m, h⟩ => ⟨-m, by rw [h, actadd, add_neg_cancel, act0]⟩,
        fun ⟨m, h1⟩ ⟨m', h2⟩ => ⟨m + m', by rw [h2, h1, actadd]⟩⟩⟩
    have hrep : ∀ y : S.projLimit.V, ∃ m : ℤ, y = act (Quotient.mk r y).out m :=
      fun y => Quotient.mk_out' (s₁ := r) y
    choose n hn using hrep
    have hA : ∀ y : S.projLimit.V, ∃ F : ℤ → ℂ, ∀ m, F (m + 1) - F m = g (ce (act y m)) :=
      fun y => antider (fun m => g (ce (act y m)))
    choose A hA using hA
    refine ⟨fun y => A (Quotient.mk r y).out (n y), ?_⟩
    funext e
    show A (Quotient.mk r (S.projLimit.tgt e)).out (n (S.projLimit.tgt e)) -
      A (Quotient.mk r (S.projLimit.src e)).out (n (S.projLimit.src e)) = g e
    have hq : Quotient.mk r (act (cv e) 1) = Quotient.mk r (cv e) :=
      Quotient.sound (s := r) (a := act (cv e) 1) (b := cv e)
        (show ∃ m : ℤ, cv e = act (act (cv e) 1) m from
          ⟨-1, by rw [actadd, add_neg_cancel, act0]⟩)
    have hn1 : n (act (cv e) 1) = n (cv e) + 1 := by
      apply hinj (Quotient.mk r (cv e)).out
      have h1 := hn (act (cv e) 1)
      rw [hq] at h1
      rw [← h1, ← actadd, ← hn (cv e)]
    rw [htgt e, hsrc e, hq, hn1, hA, ← hn (cv e), hcecv]
  -- the cycle: functions of total sum zero are coboundaries
  have cyc : ∀ (n : ℕ) [NeZero n] (h' : ZMod n → ℂ), ∑ x, h' x = 0 →
      ∃ pot : ZMod n → ℂ, ∀ e, pot (e + 1) - pot e = h' e := by
    intro n _ h' hs
    have hsum : ∑ l ∈ Finset.range n, h' l = 0 := by
      rw [← hs]
      exact Finset.sum_bij' (fun l _ => (l : ZMod n)) (fun x _ => x.val)
        (fun l _ => Finset.mem_univ _) (fun x _ => Finset.mem_range.mpr (ZMod.val_lt x))
        (fun l hl => ZMod.val_cast_of_lt (Finset.mem_range.mp hl))
        (fun x _ => ZMod.natCast_zmod_val x) (fun l _ => rfl)
    refine ⟨fun x => ∑ l ∈ Finset.range x.val, h' l, fun e => ?_⟩
    obtain ⟨m, hm, rfl⟩ : ∃ m, m < n ∧ (m : ZMod n) = e :=
      ⟨e.val, ZMod.val_lt e, ZMod.natCast_zmod_val e⟩
    have e2 : (m : ZMod n).val = m := ZMod.val_cast_of_lt hm
    rcases Nat.lt_or_ge (m + 1) n with h1 | h1
    · have e1 : ((m : ZMod n) + 1).val = m + 1 := by
        rw [← Nat.cast_add_one, ZMod.val_cast_of_lt h1]
      simp only [e1, e2, Finset.sum_range_succ]
      ring
    · have hm1 : m + 1 = n := by omega
      have e1 : ((m : ZMod n) + 1).val = 0 := by
        rw [← Nat.cast_add_one, hm1, ZMod.natCast_self, ZMod.val_zero]
      have hsum' : ∑ l ∈ Finset.range (m + 1), h' l = 0 := by rw [hm1]; exact hsum
      rw [Finset.sum_range_succ] at hsum'
      simp only [e1, e2, Finset.sum_range_zero]
      linear_combination (-1 : ℂ) * hsum'
  -- compactly supported direct limit is spanned by one class
  have hspan : ∀ (i : ℕ) (h : (S.obj i).E →₀ ℂ), ∃ c : ℂ,
      Module.DirectLimit.of ℂ ℕ (fun k => Hc1 (S.obj k) (hloc' k))
          (fun i j hij => @pullbackHc1 (S.obj j) (S.obj i) (hfinV' j) (hfinE' j) (hloc' j)
            (hloc' i) (S.map i j hij)) i (Submodule.Quotient.mk h) =
        c • Module.DirectLimit.of ℂ ℕ (fun k => Hc1 (S.obj k) (hloc' k))
          (fun i j hij => @pullbackHc1 (S.obj j) (S.obj i) (hfinV' j) (hfinE' j) (hloc' j)
            (hloc' i) (S.map i j hij)) 0
          (Submodule.Quotient.mk
            (Finsupp.ofSupportFinite (fun _ : ZMod (2 ^ 0) => (1 : ℂ)) (Set.toFinite _))) := by
    intro i h
    obtain ⟨c, hc⟩ : ∃ c : ℂ, c = (∑ e : ZMod (2 ^ i), h e) / ((2 ^ i : ℕ) : ℂ) := ⟨_, rfl⟩
    refine ⟨c, ?_⟩
    rw [← Module.DirectLimit.of_f (i := 0) (j := i) (hij := Nat.zero_le i), ← map_smul]
    congr 1
    simp only [pullbackHc1, Submodule.mapQ_apply]
    rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.eq]
    have h2 : ((2 ^ i : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (pow_ne_zero _ two_ne_zero)
    have hsz : ∑ x : ZMod (2 ^ i), (h x - c) = 0 := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul, hc]
      linear_combination (-(∑ e : ZMod (2 ^ i), h e)) * mul_inv_cancel₀ h2
    obtain ⟨pot, hpot⟩ := cyc (2 ^ i) (fun e => h e - c) hsz
    refine ⟨(Finsupp.equivFunOnFinite.symm pot : ZMod (2 ^ i) →₀ ℂ), ?_⟩
    ext e
    rw [Finsupp.sub_apply, Finsupp.smul_apply]
    show pot ((e : ZMod (2 ^ i)) + 1) - pot e = h e - c • (1 : ℂ)
    rw [smul_eq_mul, mul_one]
    exact hpot e
  -- independence of two Dirac classes on the limit
  have L : ∀ (y z : S.projLimit.V), (∀ m : ℤ, z ≠ act y m) → ∀ p q : ℂ,
      p • Finsupp.single (ce y) (1 : ℂ) + q • Finsupp.single (ce z) 1 ∈
        LinearMap.range (coboundaryC S.projLimit hXp) → p = 0 := by
    intro y z hz p q hmem
    have hz2 : ∀ m : ℤ, ce z ≠ ce (act y m) := fun m h => hz m (by
      have h' := congrArg cv h
      rwa [hcvce, hcvce] at h')
    obtain ⟨f, hf⟩ := hmem
    have hfin : (act y ⁻¹' Function.support f).Finite :=
      Set.Finite.preimage (fun a _ b _ hab => hinj y a b hab) f.hasFiniteSupport
    obtain ⟨N0, hN0⟩ := hfin.bddAbove
    obtain ⟨N1, hN1⟩ := hfin.bddBelow
    obtain ⟨N, hNpos, hzero⟩ : ∃ N : ℕ, 1 ≤ N ∧
        ∀ m : ℤ, ((N : ℤ) ≤ m ∨ m ≤ -(N : ℤ)) → f (act y m) = 0 := by
      refine ⟨N0.natAbs + N1.natAbs + 1, by omega, fun m hm => ?_⟩
      by_contra hne
      have h0 := mem_upperBounds.mp hN0 m hne
      have h1 := mem_lowerBounds.mp hN1 m hne
      omega
    have hterm : ∀ m : ℤ, (coboundaryC S.projLimit hXp f) (ce (act y m)) =
        f (act y (m + 1)) - f (act y m) := by
      intro m
      show f (S.projLimit.tgt (ce (act y m))) - f (S.projLimit.src (ce (act y m))) = _
      rw [htgt, hsrc, hcvce, actadd]
    have hstep : ∀ k : ℕ, (coboundaryC S.projLimit hXp f) (ce (act y ((k : ℤ) - N))) =
        f (act y (((k + 1 : ℕ) : ℤ) - N)) - f (act y ((k : ℤ) - N)) := by
      intro k
      rw [hterm]
      have e : (k : ℤ) - N + 1 = ((k + 1 : ℕ) : ℤ) - N := by omega
      rw [e]
    have hlhs : ∑ k ∈ Finset.range (2 * N),
        (coboundaryC S.projLimit hXp f) (ce (act y ((k : ℤ) - N))) = 0 := by
      rw [Finset.sum_congr rfl (fun k _ => hstep k)]
      refine (Finset.sum_range_sub (fun k : ℕ => f (act y ((k : ℤ) - N))) (2 * N)).trans ?_
      show f (act y (((2 * N : ℕ) : ℤ) - N)) - f (act y (((0 : ℕ) : ℤ) - N)) = 0
      rw [hzero _ (Or.inl (by omega)), hzero _ (Or.inr (by omega)), sub_zero]
    have hval : ∀ k : ℕ, (p • Finsupp.single (ce y) (1 : ℂ) +
        q • Finsupp.single (ce z) 1 : S.projLimit.E →₀ ℂ) (ce (act y ((k : ℤ) - N))) =
          if k = N then p else 0 := by
      intro k
      have hyc : (ce y = ce (act y ((k : ℤ) - N))) ↔ k = N :=
        ⟨fun h => by
          have h' := congrArg cv h
          rw [hcvce, hcvce] at h'
          have := hinj y 0 _ ((act0 y).trans h')
          omega,
          fun h => by rw [h, sub_self, act0]⟩
      rw [Finsupp.add_apply, Finsupp.smul_apply, Finsupp.smul_apply, Finsupp.single_apply,
        Finsupp.single_apply, if_neg (hz2 _), smul_zero, add_zero]
      by_cases hk : k = N
      · rw [if_pos (hyc.mpr hk), if_pos hk, smul_eq_mul, mul_one]
      · rw [if_neg (mt hyc.mp hk), if_neg hk, smul_zero]
    have hrhs : ∑ k ∈ Finset.range (2 * N), (p • Finsupp.single (ce y) (1 : ℂ) +
        q • Finsupp.single (ce z) 1 : S.projLimit.E →₀ ℂ) (ce (act y ((k : ℤ) - N))) = p := by
      rw [Finset.sum_congr rfl (fun k _ => hval k)]
      simp only [Finset.sum_ite_eq', Finset.mem_range]
      rw [if_pos (by omega)]
    have key : ∑ k ∈ Finset.range (2 * N),
        (coboundaryC S.projLimit hXp f) (ce (act y ((k : ℤ) - N))) =
        ∑ k ∈ Finset.range (2 * N), (p • Finsupp.single (ce y) (1 : ℂ) +
          q • Finsupp.single (ce z) 1 : S.projLimit.E →₀ ℂ) (ce (act y ((k : ℤ) - N))) := by
      rw [hf]
    rw [hlhs, hrhs] at key
    exact key.symm
  -- two threads on different lines: 0 and the 2-adic number -1/3
  obtain ⟨y0, hy0⟩ : ∃ y0 : S.projLimit.V, ∀ k, (y0.1 k : ZMod (2 ^ k)) = 0 :=
    ⟨⟨fun k => 0, fun i j h => map_zero (ZMod.castHom (pow_dvd_pow 2 h) (ZMod (2 ^ i)))⟩,
      fun k => rfl⟩
  obtain ⟨z, hzk⟩ : ∃ z : S.projLimit.V, ∀ k,
      (z.1 k : ZMod (2 ^ k)) = ((∑ l ∈ Finset.range k, 4 ^ l : ℕ) : ZMod (2 ^ k)) :=
    ⟨⟨fun k => ((∑ l ∈ Finset.range k, 4 ^ l : ℕ) : ZMod (2 ^ k)), fun i j h => by
        show ZMod.castHom (pow_dvd_pow 2 h) (ZMod (2 ^ i))
            ((∑ l ∈ Finset.range j, 4 ^ l : ℕ) : ZMod (2 ^ j)) =
          ((∑ l ∈ Finset.range i, 4 ^ l : ℕ) : ZMod (2 ^ i))
        rw [map_natCast, ← Finset.sum_range_add_sum_Ico _ h, Nat.cast_add,
          (ZMod.natCast_eq_zero_iff _ _).mpr (Finset.dvd_sum fun l hl =>
            (pow_dvd_pow 2 (Finset.mem_Ico.mp hl).1).trans
              (pow_dvd_pow_of_dvd (by norm_num) l)), add_zero]⟩, fun k => rfl⟩
  have hgeom : ∀ k : ℕ, 3 * (∑ l ∈ Finset.range k, 4 ^ l) + 1 = 4 ^ k := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_range_succ, pow_succ]
      omega
  have hz : ∀ m : ℤ, z ≠ act y0 m := by
    intro m h
    have hk : ∀ k : ℕ, ((2 ^ k : ℕ) : ℤ) ∣ 3 * m + 1 := by
      intro k
      have h1 := congrArg (fun w : S.projLimit.V => (w.1 k : ZMod (2 ^ k))) h
      simp only [hact, hy0, hzk, zero_add] at h1
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
      calc ((3 * m + 1 : ℤ) : ZMod (2 ^ k)) = 3 * (m : ZMod (2 ^ k)) + 1 := by
            rw [Int.cast_add, Int.cast_mul, Int.cast_ofNat, Int.cast_one]
        _ = 3 * ((∑ l ∈ Finset.range k, 4 ^ l : ℕ) : ZMod (2 ^ k)) + 1 := by rw [h1]
        _ = ((3 * (∑ l ∈ Finset.range k, 4 ^ l) + 1 : ℕ) : ZMod (2 ^ k)) := by
            rw [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
        _ = ((4 ^ k : ℕ) : ZMod (2 ^ k)) := by rw [hgeom k]
        _ = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr (pow_dvd_pow_of_dvd (by norm_num) k)
    have h0 := Int.eq_zero_of_abs_lt_dvd (hk (3 * m + 1).natAbs)
      (by rw [Int.abs_eq_natAbs]; exact_mod_cast Nat.lt_two_pow_self)
    omega
  have hz' : ∀ m : ℤ, y0 ≠ act z m := fun m h =>
    hz (-m) (by rw [h, actadd, add_neg_cancel, act0])
  -- the H^1 direct system and the nonzero class of the constant function
  have hDS : DirectedSystem (fun k => H1 (S.obj k)) (fun i j h => pullbackH1 (S.map i j h)) := by
    constructor
    · intro i x
      obtain ⟨g, rfl⟩ := Submodule.Quotient.mk_surjective _ x
      exact congrArg (Submodule.Quotient.mk (p := LinearMap.range (coboundary (S.obj i))))
        (funext fun e => congrArg g (hid i e))
    · intro k j i hij hjk x
      obtain ⟨g, rfl⟩ := Submodule.Quotient.mk_surjective _ x
      exact congrArg (Submodule.Quotient.mk (p := LinearMap.range (coboundary (S.obj k))))
        (funext fun e => congrArg g (hcomp i j k hij hjk e).symm)
  have hw1 : ∀ j : ℕ, (Submodule.Quotient.mk (fun _ => (1 : ℂ)) : H1 (S.obj j)) ≠ 0 := by
    intro j h0
    obtain ⟨f, hf⟩ := (Submodule.Quotient.mk_eq_zero _).mp h0
    have hs : ∑ e : ZMod (2 ^ j), (f (e + 1) - f e) = ∑ e : ZMod (2 ^ j), (1 : ℂ) :=
      Finset.sum_congr rfl (fun e _ => congrFun hf e)
    have hshift : ∑ e : ZMod (2 ^ j), f (e + 1) = ∑ e : ZMod (2 ^ j), f e :=
      Fintype.sum_equiv (Equiv.addRight 1) _ _ (fun e => rfl)
    rw [Finset.sum_sub_distrib, hshift, sub_self, Finset.sum_const, Finset.card_univ, ZMod.card,
      nsmul_eq_mul, mul_one] at hs
    exact (Nat.cast_ne_zero.mpr (pow_ne_zero j two_ne_zero)) hs.symm
  refine ⟨S, hfinV', hfinE', hloc', hXp, ?_, ?_⟩
  · refine ⟨fun eqv => ?_⟩
    obtain ⟨i1, x1, hx1⟩ := Module.DirectLimit.exists_of
      (eqv (Submodule.Quotient.mk (Finsupp.single (ce y0) (1 : ℂ))))
    obtain ⟨h1, rfl⟩ := Submodule.Quotient.mk_surjective _ x1
    obtain ⟨α, hα⟩ := hspan i1 h1
    obtain ⟨i2, x2, hx2⟩ := Module.DirectLimit.exists_of
      (eqv (Submodule.Quotient.mk (Finsupp.single (ce z) (1 : ℂ))))
    obtain ⟨h2, rfl⟩ := Submodule.Quotient.mk_surjective _ x2
    obtain ⟨β, hβ⟩ := hspan i2 h2
    have hα' := hx1.symm.trans hα
    have hβ' := hx2.symm.trans hβ
    have hrel : eqv (Submodule.Quotient.mk (β • Finsupp.single (ce y0) (1 : ℂ))) =
        eqv (Submodule.Quotient.mk (α • Finsupp.single (ce z) (1 : ℂ))) := by
      rw [Submodule.Quotient.mk_smul, Submodule.Quotient.mk_smul, map_smul, map_smul, hα', hβ',
        smul_smul, smul_smul, mul_comm]
    have hmem := (Submodule.Quotient.eq _).mp (eqv.injective hrel)
    have hβ0 : β = 0 := L y0 z hz β (-α) (by rw [neg_smul, ← sub_eq_add_neg]; exact hmem)
    have hα0 : α = 0 := by
      have := L z y0 hz' (-α) β (by rw [neg_smul, add_comm, ← sub_eq_add_neg]; exact hmem)
      exact neg_eq_zero.mp this
    rw [hα0, zero_smul] at hα'
    have h3 := (Submodule.Quotient.mk_eq_zero _).mp ((map_eq_zero_iff eqv eqv.injective).mp hα')
    exact one_ne_zero (L y0 z hz 1 0 (by rw [one_smul, zero_smul, add_zero]; exact h3))
  · refine ⟨fun eqv => ?_⟩
    have hall : ∀ w, eqv.symm w = 0 := fun w => by
      obtain ⟨g, hg⟩ := Submodule.Quotient.mk_surjective _ (eqv.symm w)
      rw [← hg]
      exact (Submodule.Quotient.mk_eq_zero _).mpr (hpot g)
    have h0 := (eqv.symm_apply_eq.mp (hall (Module.DirectLimit.of ℂ ℕ
      (fun k => H1 (S.obj k)) _ 0 (Submodule.Quotient.mk (fun _ => (1 : ℂ)))))).trans
        (map_zero eqv)
    obtain ⟨j, hj, hz0⟩ := Module.DirectLimit.of.zero_exact h0
    exact hw1 j hz0
