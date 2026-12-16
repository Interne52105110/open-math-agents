import OMAStatements.S_mo_364548
import Mathlib

/-!
For a missing generator j, conjugation by g times c j reverses the trace integrand.
Only the full blade contributes, with the chirality factors cancelling.
-/

open OMA.S_mo_364548 in
theorem OMA.solution : type_of% @OMA.S_mo_364548.main := by
  intro m d c g b hg hc ha hgc hb a
  have vanish (s : Finset (Fin (2*m))) (hs : s ≠ Finset.univ) :
      Matrix.trace (g * (blade c s * b)) = 0 := by
    obtain ⟨j, hj⟩ := Set.not_subset.mp (show ¬ (Set.univ : Set (Fin (2*m))) ⊆ ↑s from
      fun h => hs (Finset.eq_univ_of_forall fun i => h (Set.mem_univ i)))
    let u := g * c j
    have hu : u * u = 1 := by
      unfold u
      rw [← mul_assoc, mul_assoc g, ← neg_eq_iff_eq_neg.mpr (hgc j), mul_neg,
        ← mul_assoc, hg, one_mul, neg_mul, hc, neg_neg]
    have hub : u * b = b * u := by
      unfold u
      rw [mul_assoc, hb, ← mul_assoc, ← mul_assoc, ← mul_assoc, hg, one_mul, mul_assoc]
    have hul (l : List (Fin (2*m))) (hl : j ∉ l) :
        u * (l.map c).prod = (l.map c).prod * u := by
      induction l with
      | nil => simp
      | cons i l ih =>
        simp only [List.mem_cons, not_or] at hl
        have hi : u * c i = c i * u := by
          unfold u
          rw [mul_assoc, ha j i hl.1, mul_neg, ← mul_assoc, hgc, neg_mul, neg_neg, mul_assoc]
        rw [List.map_cons, List.prod_cons, ← mul_assoc, hi, mul_assoc, ih hl.2, mul_assoc]
    have hubl : u * blade c s = blade c s * u :=
      hul _ (by simpa using hj.2)
    have hug : u * g = -(g * u) := by
      unfold u
      rw [mul_assoc, ← neg_eq_iff_eq_neg.mpr (hgc j), mul_neg]
    let z := g * (blade c s * b)
    have huz : u * z = -(z * u) := by
      unfold z
      rw [← mul_assoc, hug, neg_mul, mul_assoc, ← mul_assoc u, hubl,
        mul_assoc, hub, mul_assoc g, mul_assoc]
    have ht := Matrix.trace_mul_comm u (u * z)
    rw [← mul_assoc, hu, one_mul, huz, neg_mul, mul_assoc, hu, mul_one,
      Matrix.trace_neg] at ht
    change Matrix.trace z = 0
    linear_combination ht / 2
  unfold relativeSupertrace supertrace cliffordAction chirality berezin
  simp only [Finset.sum_mul, Finset.mul_sum, Matrix.trace_sum, Matrix.smul_mul,
    Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul]
  rw [Finset.sum_eq_single_of_mem Finset.univ (Finset.mem_univ _)]
  · have h : (-2 * Complex.I) ^ m * (2 : ℂ)⁻¹ ^ m * Complex.I ^ m = 1 := by
          rw [← mul_pow, ← mul_pow, show -2 * Complex.I * (2 : ℂ)⁻¹ * Complex.I = 1 by
                linear_combination -Complex.I_sq, one_pow]
    linear_combination -a Finset.univ * Matrix.trace (g * (blade c Finset.univ * b)) * h
  · intro s _ hs
    rw [vanish s hs, mul_zero]
