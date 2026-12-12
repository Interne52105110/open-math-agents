import OMAStatements.S_mo_229321
import Mathlib

/-!
Step 1: for `p = 1 mod 4` the affine point count `N` of `y^2 = x^3 - x` is `3 mod 4` (three points
with `y = 0`; the others come in packets of four under `(x, y) -> (-x, i y)`, which we count with
two halving bijections), hence `a p = p - N` is `2 mod 4`, in particular nonzero.
Step 2: if `z^2 - a z + p = 0` and `w = z / sqrt p` then `(w + 1/w)^2 * p = a^2`.
Part one: if `w` were a root of unity, `(w + 1/w)^2 = a^2 / p` would be a rational algebraic
integer, so `p ∣ a`, while `|w + 1/w| ≤ 2` gives `a^2 ≤ 4 p`: impossible for `a ≠ 0`, `p ≥ 5`.
Part two: `w ↦ (w + 1/w)^2` takes the values `a_p^2 / p`, pairwise distinct for distinct primes
(compare `p`-adic valuations), and there are infinitely many primes `p = 1 mod 4`.
-/

theorem OMA.solution : type_of% @OMA.S_mo_229321.main := by
  have ha : ∀ p : ℕ, p.Prime → p % 4 = 1 → OMA.S_mo_229321.a p ≠ 0 := by
    intro p hp h4 h0
    have hfp : Fact p.Prime := ⟨hp⟩
    have hf2 : Fact (2 < p) := ⟨by have := hp.two_le; omega⟩
    obtain ⟨i, hi⟩ := ZMod.exists_sq_eq_neg_one_iff.2 (show p % 4 ≠ 3 by omega)
    have hi0 : i ≠ 0 := by
      intro h
      rw [h, mul_zero] at hi
      exact one_ne_zero (neg_eq_zero.1 hi)
    have hself : ∀ y : ZMod p, -y = y → y = 0 := by
      intro y h
      by_contra hy
      apply ZMod.neg_one_ne_one (n := p)
      apply mul_left_cancel₀ hy
      rw [mul_neg, mul_one]
      exact h
    have half : ∀ (s : Finset (ZMod p × ZMod p)) (R : ZMod p × ZMod p → Prop) [DecidablePred R]
        (g g' : ZMod p × ZMod p → ZMod p × ZMod p),
        (∀ a ∈ s, R a → g a ∈ s ∧ ¬ R (g a) ∧ g' (g a) = a) →
        (∀ a ∈ s, ¬ R a → g' a ∈ s ∧ R (g' a) ∧ g (g' a) = a) →
        s.card = 2 * (s.filter R).card := by
      intro s R _ g g' h1 h2
      have e1 := Finset.card_filter_add_card_filter_not (s := s) R
      have e2 : (s.filter R).card = (s.filter (fun a => ¬ R a)).card :=
        Finset.card_bij' (fun a _ => g a) (fun a _ => g' a)
          (fun a ha => Finset.mem_filter.2
            ⟨(h1 a (Finset.mem_filter.1 ha).1 (Finset.mem_filter.1 ha).2).1,
              (h1 a (Finset.mem_filter.1 ha).1 (Finset.mem_filter.1 ha).2).2.1⟩)
          (fun a ha => Finset.mem_filter.2
            ⟨(h2 a (Finset.mem_filter.1 ha).1 (Finset.mem_filter.1 ha).2).1,
              (h2 a (Finset.mem_filter.1 ha).1 (Finset.mem_filter.1 ha).2).2.1⟩)
          (fun a ha => (h1 a (Finset.mem_filter.1 ha).1 (Finset.mem_filter.1 ha).2).2.2)
          (fun a ha => (h2 a (Finset.mem_filter.1 ha).1 (Finset.mem_filter.1 ha).2).2.2)
      omega
    obtain ⟨T, hTm, hTc⟩ : ∃ T : Finset (ZMod p × ZMod p),
        (∀ a : ZMod p × ZMod p, a ∈ T ↔ a.2 ^ 2 = a.1 ^ 3 - a.1) ∧
        Nat.card {xy : ZMod p × ZMod p // xy.2 ^ 2 = xy.1 ^ 3 - xy.1} = T.card :=
      ⟨Finset.univ.filter (fun xy : ZMod p × ZMod p => xy.2 ^ 2 = xy.1 ^ 3 - xy.1),
        fun a => by
          rw [Finset.mem_filter]
          exact and_iff_right (Finset.mem_univ a),
        by rw [Nat.card_eq_fintype_card, Fintype.card_subtype]⟩
    have hT0 : (T.filter (fun a => a.2 = 0)).card = 3 := by
      have e : T.filter (fun a => a.2 = 0)
          = {((0 : ZMod p), (0 : ZMod p)), ((1 : ZMod p), (0 : ZMod p)),
              ((-1 : ZMod p), (0 : ZMod p))} := by
        ext a
        rw [Finset.mem_filter, hTm, Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro ⟨hC, hy⟩
          rw [hy] at hC
          have hx : a.1 * ((a.1 - 1) * (a.1 + 1)) = 0 := by
            linear_combination (-1 : ZMod p) * hC
          rcases mul_eq_zero.1 hx with h | h
          · exact Or.inl (Prod.ext h hy)
          · rcases mul_eq_zero.1 h with h | h
            · exact Or.inr (Or.inl (Prod.ext (sub_eq_zero.1 h) hy))
            · exact Or.inr (Or.inr (Prod.ext (eq_neg_of_add_eq_zero_left h) hy))
        · rintro (h | h | h)
          · rw [h]
            exact ⟨show (0 : ZMod p) ^ 2 = 0 ^ 3 - 0 by ring, rfl⟩
          · rw [h]
            exact ⟨show (0 : ZMod p) ^ 2 = 1 ^ 3 - 1 by ring, rfl⟩
          · rw [h]
            exact ⟨show (0 : ZMod p) ^ 2 = (-1) ^ 3 - (-1) by ring, rfl⟩
      exact Finset.card_eq_three.2 ⟨_, _, _,
        fun h => zero_ne_one (congrArg Prod.fst h),
        fun h => neg_ne_zero.2 one_ne_zero (congrArg Prod.fst h).symm,
        fun h => ZMod.neg_one_ne_one (n := p) (congrArg Prod.fst h).symm, e⟩
    have hsplit := Finset.card_filter_add_card_filter_not (s := T)
      (fun a : ZMod p × ZMod p => a.2 = 0)
    have hBm : ∀ a : ZMod p × ZMod p, a ∈ T.filter (fun a => ¬ a.2 = 0) ↔
        (a.2 ^ 2 = a.1 ^ 3 - a.1 ∧ ¬ a.2 = 0) := by
      intro a
      rw [Finset.mem_filter, hTm]
    have hρ1 : ∀ a ∈ T.filter (fun a => ¬ a.2 = 0), a.1.val < (-a.1).val →
        ((-a.1, i * a.2) : ZMod p × ZMod p) ∈ T.filter (fun a => ¬ a.2 = 0) ∧
        ¬ ((-a.1).val < (- -a.1).val) ∧
        ((- -a.1, -(i * (i * a.2))) : ZMod p × ZMod p) = a := by
      intro a ha hQ
      have hC := (hBm a).1 ha
      refine ⟨(hBm _).2 ⟨?_, ?_⟩, ?_, ?_⟩
      · show (i * a.2) ^ 2 = (-a.1) ^ 3 - (-a.1)
        linear_combination (-1 : ZMod p) * hC.1 - a.2 ^ 2 * hi
      · show ¬ i * a.2 = 0
        exact mul_ne_zero hi0 hC.2
      · rw [neg_neg]
        exact lt_asymm hQ
      · exact Prod.ext (neg_neg _) (show -(i * (i * a.2)) = a.2 by linear_combination a.2 * hi)
    have hρ2 : ∀ a ∈ T.filter (fun a => ¬ a.2 = 0), ¬ a.1.val < (-a.1).val →
        ((-a.1, -(i * a.2)) : ZMod p × ZMod p) ∈ T.filter (fun a => ¬ a.2 = 0) ∧
        (-a.1).val < (- -a.1).val ∧
        ((- -a.1, i * -(i * a.2)) : ZMod p × ZMod p) = a := by
      intro a ha hQ
      have hC := (hBm a).1 ha
      refine ⟨(hBm _).2 ⟨?_, ?_⟩, ?_, ?_⟩
      · show (-(i * a.2)) ^ 2 = (-a.1) ^ 3 - (-a.1)
        linear_combination (-1 : ZMod p) * hC.1 - a.2 ^ 2 * hi
      · show ¬ -(i * a.2) = 0
        exact neg_ne_zero.2 (mul_ne_zero hi0 hC.2)
      · rw [neg_neg]
        have hx0 : a.1 ≠ 0 := by
          intro h
          have h2 : a.2 ^ 2 = 0 := by
            rw [hC.1, h]
            ring
          exact hC.2 ((pow_eq_zero_iff two_ne_zero).1 h2)
        exact lt_of_le_of_ne (not_lt.1 hQ) (fun h => hx0 (hself _ (ZMod.val_injective p h)))
      · exact Prod.ext (neg_neg _) (show i * -(i * a.2) = a.2 by linear_combination a.2 * hi)
    have hB1 := half (T.filter (fun a => ¬ a.2 = 0)) (fun a => a.1.val < (-a.1).val)
      (fun a => (-a.1, i * a.2)) (fun a => (-a.1, -(i * a.2))) hρ1 hρ2
    have hτ1 : ∀ a ∈ (T.filter (fun a => ¬ a.2 = 0)).filter (fun a => a.1.val < (-a.1).val),
        a.2.val < (-a.2).val →
        ((a.1, -a.2) : ZMod p × ZMod p) ∈
          (T.filter (fun a => ¬ a.2 = 0)).filter (fun a => a.1.val < (-a.1).val) ∧
        ¬ ((-a.2).val < (- -a.2).val) ∧
        ((a.1, - -a.2) : ZMod p × ZMod p) = a := by
      intro a ha hP
      have haB := (Finset.mem_filter.1 ha).1
      have hQ := (Finset.mem_filter.1 ha).2
      have hC := (hBm a).1 haB
      refine ⟨Finset.mem_filter.2 ⟨(hBm _).2 ⟨?_, ?_⟩, hQ⟩, ?_, Prod.ext rfl (neg_neg _)⟩
      · show (-a.2) ^ 2 = a.1 ^ 3 - a.1
        rw [neg_sq]
        exact hC.1
      · show ¬ -a.2 = 0
        exact neg_ne_zero.2 hC.2
      · rw [neg_neg]
        exact lt_asymm hP
    have hτ2 : ∀ a ∈ (T.filter (fun a => ¬ a.2 = 0)).filter (fun a => a.1.val < (-a.1).val),
        ¬ a.2.val < (-a.2).val →
        ((a.1, -a.2) : ZMod p × ZMod p) ∈
          (T.filter (fun a => ¬ a.2 = 0)).filter (fun a => a.1.val < (-a.1).val) ∧
        (-a.2).val < (- -a.2).val ∧
        ((a.1, - -a.2) : ZMod p × ZMod p) = a := by
      intro a ha hP
      have haB := (Finset.mem_filter.1 ha).1
      have hQ := (Finset.mem_filter.1 ha).2
      have hC := (hBm a).1 haB
      refine ⟨Finset.mem_filter.2 ⟨(hBm _).2 ⟨?_, ?_⟩, hQ⟩, ?_, Prod.ext rfl (neg_neg _)⟩
      · show (-a.2) ^ 2 = a.1 ^ 3 - a.1
        rw [neg_sq]
        exact hC.1
      · show ¬ -a.2 = 0
        exact neg_ne_zero.2 hC.2
      · rw [neg_neg]
        exact lt_of_le_of_ne (not_lt.1 hP) (fun h => hC.2 (hself _ (ZMod.val_injective p h)))
    have hB2 := half ((T.filter (fun a => ¬ a.2 = 0)).filter (fun a => a.1.val < (-a.1).val))
      (fun a => a.2.val < (-a.2).val) (fun a => (a.1, -a.2)) (fun a => (a.1, -a.2)) hτ1 hτ2
    have h0' : (p : ℤ) - (Nat.card {xy : ZMod p × ZMod p // xy.2 ^ 2 = xy.1 ^ 3 - xy.1} : ℤ)
        = 0 := h0
    rw [hTc] at h0'
    omega
  have hkey : ∀ p : ℕ, p.Prime → ∀ z : ℂ,
      z ^ 2 - (OMA.S_mo_229321.a p : ℂ) * z + (p : ℂ) = 0 →
      (z / (Real.sqrt p : ℂ) + (z / (Real.sqrt p : ℂ))⁻¹) ^ 2 * (p : ℂ)
        = (OMA.S_mo_229321.a p : ℂ) ^ 2 := by
    intro p hp z hz
    have hp0 : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hp.ne_zero
    have hs : (Real.sqrt p : ℂ) * (Real.sqrt p : ℂ) = (p : ℂ) := by
      rw [← Complex.ofReal_mul, Real.mul_self_sqrt (Nat.cast_nonneg p), Complex.ofReal_natCast]
    have hs0 : (Real.sqrt p : ℂ) ≠ 0 := by
      intro h
      rw [h, mul_zero] at hs
      exact hp0 hs.symm
    have hz0 : z ≠ 0 := by
      intro h
      rw [h] at hz
      apply hp0
      linear_combination hz
    have h3 : z * z + (Real.sqrt p : ℂ) * (Real.sqrt p : ℂ)
        = (OMA.S_mo_229321.a p : ℂ) * z := by
      linear_combination hz + hs
    rw [inv_div, div_add_div _ _ hs0 hz0, h3, div_pow, div_mul_eq_mul_div,
      div_eq_iff (pow_ne_zero 2 (mul_ne_zero hs0 hz0))]
    linear_combination (-((OMA.S_mo_229321.a p : ℂ) ^ 2 * z ^ 2)) * hs
  refine ⟨?_, ?_⟩
  · intro p hp h4 n hn z hz hw
    have hkp := hkey p hp z hz
    generalize z / (Real.sqrt p : ℂ) = w at hkp hw
    have hpC : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hp.ne_zero
    have hpQ : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.2 hp.ne_zero
    have hc : IsIntegral ℤ ((w + w⁻¹) ^ 2) := by
      have h1 : IsIntegral ℤ w := IsIntegral.of_pow hn (by
        rw [hw]
        exact isIntegral_one)
      have h2 : IsIntegral ℤ w⁻¹ := IsIntegral.of_pow hn (by
        rw [inv_pow, hw, inv_one]
        exact isIntegral_one)
      exact (h1.add h2).pow 2
    have hq : (w + w⁻¹) ^ 2
        = (((OMA.S_mo_229321.a p : ℚ) ^ 2 / (p : ℚ) : ℚ) : ℂ) := by
      push_cast
      rw [eq_div_iff hpC]
      exact hkp
    have hI : IsIntegral ℤ ((OMA.S_mo_229321.a p : ℚ) ^ 2 / (p : ℚ)) := by
      have h : IsIntegral ℤ (algebraMap ℚ ℂ ((OMA.S_mo_229321.a p : ℚ) ^ 2 / (p : ℚ))) := by
        rw [eq_ratCast, ← hq]
        exact hc
      exact (isIntegral_algebraMap_iff (algebraMap ℚ ℂ).injective).1 h
    obtain ⟨m, hm⟩ := IsIntegrallyClosed.isIntegral_iff.1 hI
    rw [eq_intCast] at hm
    have hmZ : m * (p : ℤ) = (OMA.S_mo_229321.a p) ^ 2 := by
      have h : (m : ℚ) * (p : ℚ) = (OMA.S_mo_229321.a p : ℚ) ^ 2 := by
        rw [hm, div_mul_cancel₀ _ hpQ]
      exact_mod_cast h
    have hdvd : (p : ℤ) ∣ OMA.S_mo_229321.a p :=
      Int.Prime.dvd_pow' hp ⟨m, by rw [← hmZ, mul_comm]⟩
    obtain ⟨b, hb⟩ := hdvd
    have hb0 : b ≠ 0 := by
      intro h
      rw [h, mul_zero] at hb
      exact ha p hp h4 hb
    have hnw : ‖w‖ = 1 := Complex.norm_eq_one_of_pow_eq_one hw hn.ne'
    have hc2 : ‖w + w⁻¹‖ ≤ 2 := by
      have h := norm_add_le w w⁻¹
      rw [norm_inv, hnw, inv_one] at h
      linarith
    have hnorm : ‖w + w⁻¹‖ ^ 2 * (p : ℝ) = ((OMA.S_mo_229321.a p : ℤ) : ℝ) ^ 2 := by
      have h := congrArg norm hkp
      rw [norm_mul, norm_pow, Complex.norm_natCast, norm_pow, Complex.norm_intCast, sq_abs] at h
      exact h
    have hle : ((OMA.S_mo_229321.a p : ℤ) : ℝ) ^ 2 ≤ 4 * (p : ℝ) := by
      rw [← hnorm]
      exact mul_le_mul_of_nonneg_right (by nlinarith [norm_nonneg (w + w⁻¹)]) (Nat.cast_nonneg p)
    have hleZ : (OMA.S_mo_229321.a p) ^ 2 ≤ 4 * (p : ℤ) := by exact_mod_cast hle
    rw [hb] at hleZ
    have hp5 : (5 : ℤ) ≤ (p : ℤ) := by
      have := hp.two_le
      omega
    have hb1 : 1 ≤ b ^ 2 := by
      have h : 0 < b ^ 2 := by positivity
      linarith
    have h7 : (p : ℤ) * (p : ℤ) * 1 ≤ (p : ℤ) * (p : ℤ) * b ^ 2 :=
      mul_le_mul_of_nonneg_left hb1 (mul_nonneg (by linarith) (by linarith))
    have h8 : 5 * (p : ℤ) ≤ (p : ℤ) * (p : ℤ) :=
      mul_le_mul_of_nonneg_right hp5 (by linarith)
    nlinarith [h7, h8, hleZ]
  · have hP : {p : ℕ | p.Prime ∧ p % 4 = 1}.Infinite :=
      Set.infinite_of_forall_exists_gt (fun n => by
        obtain ⟨p, hp, hnp, hmod⟩ := Nat.exists_prime_gt_modEq_one n (four_ne_zero)
        exact ⟨p, ⟨hp, hmod⟩, hnp⟩)
    apply Set.Infinite.of_image (fun w : ℂ => (w + w⁻¹) ^ 2)
    refine Set.Infinite.mono ?_
      (hP.image (f := fun p : ℕ => (OMA.S_mo_229321.a p : ℂ) ^ 2 / (p : ℂ)) ?_)
    · rintro _ ⟨p, ⟨hp, h4⟩, rfl⟩
      obtain ⟨r, hr⟩ := IsAlgClosed.exists_eq_mul_self
        ((OMA.S_mo_229321.a p : ℂ) ^ 2 - 4 * (p : ℂ))
      have hz : (((OMA.S_mo_229321.a p : ℂ) + r) / 2) ^ 2
          - (OMA.S_mo_229321.a p : ℂ) * (((OMA.S_mo_229321.a p : ℂ) + r) / 2) + (p : ℂ) = 0 := by
        linear_combination (-1 / 4 : ℂ) * hr
      exact ⟨((OMA.S_mo_229321.a p : ℂ) + r) / 2 / (Real.sqrt p : ℂ),
        ⟨p, hp, h4, _, hz, rfl⟩,
        (eq_div_iff (Nat.cast_ne_zero.2 hp.ne_zero)).2 (hkey p hp _ hz)⟩
    · intro p hpm q hqm h
      obtain ⟨hp, h4⟩ := hpm
      obtain ⟨hq, h4q⟩ := hqm
      have h' : (OMA.S_mo_229321.a p : ℂ) ^ 2 / (p : ℂ)
          = (OMA.S_mo_229321.a q : ℂ) ^ 2 / (q : ℂ) := h
      rw [div_eq_div_iff (Nat.cast_ne_zero.2 hp.ne_zero) (Nat.cast_ne_zero.2 hq.ne_zero)] at h'
      have hZ : (OMA.S_mo_229321.a p) ^ 2 * (q : ℤ) = (OMA.S_mo_229321.a q) ^ 2 * (p : ℤ) := by
        exact_mod_cast h'
      have hN : (OMA.S_mo_229321.a p).natAbs ^ 2 * q = (OMA.S_mo_229321.a q).natAbs ^ 2 * p := by
        apply Int.natCast_inj.1
        simp only [Nat.cast_mul, Nat.cast_pow, Int.natCast_natAbs, sq_abs]
        exact hZ
      by_contra hne
      have hfp : Fact p.Prime := ⟨hp⟩
      have hfq : Fact q.Prime := ⟨hq⟩
      have hA : (OMA.S_mo_229321.a p).natAbs ≠ 0 := Int.natAbs_ne_zero.2 (ha p hp h4)
      have hB : (OMA.S_mo_229321.a q).natAbs ≠ 0 := Int.natAbs_ne_zero.2 (ha q hq h4q)
      have e := congrArg (padicValNat p) hN
      rw [padicValNat.mul (pow_ne_zero 2 hA) hq.ne_zero, padicValNat.mul (pow_ne_zero 2 hB)
        hp.ne_zero, padicValNat.pow, padicValNat.pow, padicValNat_primes hne,
        padicValNat_self] at e
      omega
