import OMAStatements.S_mo_404172
import Mathlib

/-!
The root `root k'` is a primitive `k'`-th root of unity, so its minimal polynomial over `ℚ` is the
cyclotomic polynomial `Φ`. Evaluating `P = Φ * (P /ₘ Φ) + P %ₘ Φ` at this root gives `S` on one side
and the value of the remainder on the other. The remainder has degree below `deg Φ`, so it vanishes at
the root only when it is the zero polynomial.
-/

open Polynomial in
theorem OMA.solution : type_of% @OMA.S_mo_404172.main := by
  intro h k l q b hk _ _ _ _ _ k' l' S
  have hpos : 0 < k' :=
    Nat.div_pos (Nat.le_of_dvd hk (Nat.gcd_dvd_left k l)) (Nat.gcd_pos_of_pos_left l hk)
  have hprim : IsPrimitiveRoot (OMA.S_mo_404172.root k') k' := by
    unfold OMA.S_mo_404172.root
    exact Complex.isPrimitiveRoot_exp k' (ne_of_gt hpos)
  have hmin : cyclotomic k' ℚ = minpoly ℚ (OMA.S_mo_404172.root k') :=
    cyclotomic_eq_minpoly_rat hprim hpos
  have hΦ : aeval (OMA.S_mo_404172.root k') (cyclotomic k' ℚ) = 0 := by
    rw [hmin]
    exact minpoly.aeval ℚ _
  have hR : OMA.S_mo_404172.phaseRemainder h l' k' q b =
      OMA.S_mo_404172.phasePolynomial h l' k' q b %ₘ cyclotomic k' ℚ := rfl
  have hRP : aeval (OMA.S_mo_404172.root k')
      (OMA.S_mo_404172.phasePolynomial h l' k' q b %ₘ cyclotomic k' ℚ) =
      aeval (OMA.S_mo_404172.root k') (OMA.S_mo_404172.phasePolynomial h l' k' q b) := by
    have hdiv := modByMonic_add_div (OMA.S_mo_404172.phasePolynomial h l' k' q b)
      (cyclotomic k' ℚ)
    conv_rhs => rw [← hdiv]
    rw [map_add, map_mul, hΦ, zero_mul, add_zero]
  have hPS : aeval (OMA.S_mo_404172.root k') (OMA.S_mo_404172.phasePolynomial h l' k' q b) = S := by
    unfold OMA.S_mo_404172.phasePolynomial
    rw [map_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [map_pow, aeval_X]
    unfold OMA.S_mo_404172.root
    rw [← Complex.exp_nat_mul]
    congr 1
    ring
  rw [hR, hRP, hPS]
  refine ⟨rfl, ⟨fun hS hR0 => hS ?_, fun hR0 hS => ?_⟩⟩
  · rw [← hPS, ← hRP, hR0, map_zero]
  · have h0 : aeval (OMA.S_mo_404172.root k')
        (OMA.S_mo_404172.phasePolynomial h l' k' q b %ₘ cyclotomic k' ℚ) = 0 := by
      rw [hRP, hPS, hS]
    have hd := minpoly.dvd ℚ (OMA.S_mo_404172.root k') h0
    rw [← hmin] at hd
    exact absurd (degree_le_of_dvd hd hR0)
      (not_le.mpr (degree_modByMonic_lt _ (cyclotomic.monic k' ℚ)))
