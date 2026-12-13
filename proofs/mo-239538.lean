import OMAStatements.S_mo_239538
import Mathlib

/-!
Choose a representation with the fewest denominator monomials.
Subtract a scalar multiple from its dilation to kill one monomial.
Minimality forces both polynomials to be eigenvectors of the same weight.
-/

open OMA.S_mo_239538 MvPolynomial in
theorem OMA.solution : type_of% @OMA.S_mo_239538.main := by
  classical
  intro q hq hpow P Q hQ h
  have hc (A : MvPolynomial (Fin 2) ℂ) (m : Fin 2 →₀ ℕ) :
      coeff m (dil q A) = q ^ m.degree * coeff m A := by
    induction A using MvPolynomial.induction_on generalizing m with
    | C a =>
      by_cases hm : m = 0
      · subst m
        simp [dil]
      · simp [dil, coeff_C_of_ne_zero hm]
    | add a b ha hb => rw [map_add, coeff_add, coeff_add, ha, hb, mul_add]
    | mul_X a i ha =>
      rw [map_mul, show dil q (X i) = C q * X i from aeval_X _ _, ← mul_assoc,
        mul_comm _ (C q), mul_assoc, coeff_C_mul]
      by_cases hi : i ∈ m.support
      · have hl : Finsupp.single i 1 ≤ m := Finsupp.single_le_iff.mpr
          (Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp hi))
        obtain ⟨k, hk⟩ := exists_add_of_le hl
        rw [add_comm] at hk
        subst m
        rw [coeff_mul_X, coeff_mul_X, ha, map_add, Finsupp.degree_single, pow_succ]
        ring
      · simp [coeff_mul_X', hi]
  let R : ℕ → Prop := fun n => ∃ A B : MvPolynomial (Fin 2) ℂ,
    B ≠ 0 ∧ P * B = Q * A ∧ B.support.card = n
  have hr : ∃ n, R n := ⟨_, P, Q, hQ, mul_comm _ _, rfl⟩
  obtain ⟨A, B, hB, hab, hn⟩ := Nat.find_spec hr
  obtain ⟨m, hm⟩ := support_nonempty.mpr hB
  let c := q ^ m.degree
  have hd : P * dil q B = Q * dil q A := by
    apply mul_right_cancel₀ (show dil q Q ≠ 0 from by
      obtain ⟨k, hk⟩ := exists_coeff_ne_zero hQ
      intro he
      have hh := hc Q k
      rw [he, coeff_zero] at hh
      exact mul_ne_zero (pow_ne_zero _ hq) hk hh.symm)
    have he := congrArg (dil q) hab
    rw [map_mul, map_mul] at he
    linear_combination -(dil q B) * h + Q * he
  have he : dil q B - C c * B = 0 := by
    by_contra hb
    have hs : (dil q B - C c * B).support ⊂ B.support := by
      constructor
      · intro k hk
        rw [mem_support_iff, coeff_sub, hc, coeff_C_mul] at hk
        exact mem_support_iff.mpr fun hz => hk (by rw [hz, mul_zero, mul_zero, sub_zero])
      · intro sub
        have hbad := mem_support_iff.mp (sub hm)
        rw [coeff_sub, hc, coeff_C_mul] at hbad
        exact hbad (sub_self _)
    have hmin := Nat.find_min' hr (show R (dil q B - C c * B).support.card from
      ⟨dil q A - C c * A, _, hb, by linear_combination hd - C c * hab, rfl⟩)
    exact (Finset.card_lt_card hs).not_ge (hn.symm ▸ hmin)
  have eb := sub_eq_zero.mp he
  have ea : dil q A = C c * A := by
    apply mul_left_cancel₀ hQ
    rw [eb] at hd
    linear_combination C c * hab - hd
  have inj (i j : ℕ) (hij : q ^ i = q ^ j) : i = j := by
    have aux (a b : ℕ) (hlt : a < b) (heq : q ^ a = q ^ b) : False := by
      apply hpow (b - a) (by omega)
      apply mul_left_cancel₀ (pow_ne_zero a hq)
      rw [← pow_add, Nat.add_sub_of_le hlt.le, mul_one, heq]
    exact le_antisymm (le_of_not_gt fun lt => aux j i lt hij.symm)
      (le_of_not_gt fun lt => aux i j lt hij)
  have hom (F : MvPolynomial (Fin 2) ℂ) (hf : dil q F = C c * F) :
      F.IsHomogeneous m.degree := by
    have eq : homogeneousComponent m.degree F = F := by
      ext k
      rw [coeff_homogeneousComponent]
      split
      · rfl
      · rename_i hne
        by_contra hnz
        have e := hc F k
        rw [hf, coeff_C_mul] at e
        exact hne (inj _ _ (mul_right_cancel₀ (Ne.symm hnz) e.symm))
    exact eq ▸ homogeneousComponent_isHomogeneous m.degree F
  exact ⟨_, A, B, hom A ea, hom B eb, hB, hab⟩
