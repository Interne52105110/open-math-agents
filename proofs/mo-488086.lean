import OMAStatements.S_mo_488086
import Mathlib

/-!
Coefficient extraction: the `n`-th coefficient of a translate is the exponential factor times the
`n`-th coefficient, and the `n`-th coefficient of the bracket is given by the Cauchy product of the
coefficients of the two differentiated series.
-/

theorem OMA.solution : type_of% @OMA.S_mo_488086.main := by
  intro k l r m _ _ _ f g n
  have hD : ∀ (j : ℕ) (h : PowerSeries ℂ) (i : ℕ),
      PowerSeries.coeff i (OMA.S_mo_488086.Dpow j h) = (i : ℂ) ^ j * PowerSeries.coeff i h :=
    fun j h i => PowerSeries.coeff_mk _ _
  have hB : PowerSeries.coeff n (OMA.S_mo_488086.bracket k l r f g) =
      ∑ j ∈ Finset.range (r + 1), OMA.S_mo_488086.weight k l r j *
        ∑ p ∈ Finset.HasAntidiagonal.antidiagonal n,
          ((p.1 : ℂ) ^ j * PowerSeries.coeff p.1 f) *
          ((p.2 : ℂ) ^ (r - j) * PowerSeries.coeff p.2 g) := by
    unfold OMA.S_mo_488086.bracket
    rw [map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_smul, smul_eq_mul, PowerSeries.coeff_mul]
    congr 1
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [hD, hD]
  have hT : ∀ (v : ℕ) (F : PowerSeries ℂ),
      PowerSeries.coeff n (OMA.S_mo_488086.translate m v F) =
        Complex.exp (2 * Real.pi * Complex.I * (v : ℂ) * (n : ℂ) / (m : ℂ)) *
          PowerSeries.coeff n F :=
    fun v F => PowerSeries.coeff_mk _ _
  unfold OMA.S_mo_488086.U
  rw [map_smul, smul_eq_mul, map_sum, mul_assoc ((m : ℂ)⁻¹), Finset.sum_mul]
  congr 1
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [hT, hB]
