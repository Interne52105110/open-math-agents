import OMAStatements.S_mo_296087
import Mathlib

/-!
Linearity: the integral of the weighted sum is the sum of p i times the integral of w i. The
integrals of the w i are all equal and add up to the integral of the constant 1, which is 1,
so each of them is 1 / n.
-/

open MeasureTheory in
theorem OMA.solution : type_of% @OMA.S_mo_296087.main := by
  intro n hn Ω _ μ _ w p hw hsum heq
  have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hn.ne'
  have h1 : ∑ i, ∫ ω, w i ω ∂μ = 1 := by
    rw [← integral_finsetSum Finset.univ (f := w) (fun i _ => hw i), integral_congr_ae hsum]
    simp
  have hm : ∀ i, ∫ ω, w i ω ∂μ = 1 / (n : ℝ) := by
    have h2 : ∑ i, ∫ ω, w i ω ∂μ = ∑ _i : Fin n, ∫ ω, w ⟨0, hn⟩ ω ∂μ :=
      Finset.sum_congr rfl (fun i _ => heq i _)
    rw [h1, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h2
    intro i
    rw [heq i ⟨0, hn⟩, eq_div_iff hn', mul_comm]
    exact h2.symm
  rw [integral_finsetSum (f := fun i a => p i * w i a) Finset.univ
    (fun i _ => (hw i).const_mul (p i))]
  simp_rw [integral_const_mul, hm]
  rw [← Finset.sum_mul, mul_one_div]
