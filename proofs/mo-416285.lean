import OMAStatements.S_mo_416285
import Mathlib

/-!
The partial derivatives are `∂X/∂x = 1`, `∂Y/∂x = 0`, `∂X/∂y = 0`, `∂Y/∂y = 1`, so
`D X = X (Y + X²)`, `D Y = Y · Y (1 + Y)` and, by the Leibniz rule,
`D (X Y) = X Y (Y + X² + Y (1 + Y))`. The three series are nonzero (power series over a field form
a domain and a variable has a coefficient equal to one) and are not units, since their constant
coefficients vanish.
-/

open OMA.S_mo_416285 in
theorem OMA.solution : type_of% @OMA.S_mo_416285.main := by
  have hXX : MvPowerSeries.pderiv ℚ false X = 1 := MvPowerSeries.pderiv_X_self
  have hXY : MvPowerSeries.pderiv ℚ false Y = 0 := MvPowerSeries.pderiv_X_of_ne (by decide)
  have hYX : MvPowerSeries.pderiv ℚ true X = 0 := MvPowerSeries.pderiv_X_of_ne (by decide)
  have hYY : MvPowerSeries.pderiv ℚ true Y = 1 := MvPowerSeries.pderiv_X_self
  have hX0 : X ≠ 0 := by
    intro h
    have h1 := congrArg (MvPowerSeries.coeff (Finsupp.single false 1)) h
    simp [OMA.S_mo_416285.X, MvPowerSeries.coeff_X] at h1
  have hY0 : Y ≠ 0 := by
    intro h
    have h1 := congrArg (MvPowerSeries.coeff (Finsupp.single true 1)) h
    simp [OMA.S_mo_416285.Y, MvPowerSeries.coeff_X] at h1
  have hcX : MvPowerSeries.constantCoeff X = (0 : ℚ) := MvPowerSeries.constantCoeff_X false
  have hcY : MvPowerSeries.constantCoeff Y = (0 : ℚ) := MvPowerSeries.constantCoeff_X true
  have hnu : ∀ f : S, MvPowerSeries.constantCoeff f = (0 : ℚ) → ¬ IsUnit f := by
    intro f hf hu
    rw [MvPowerSeries.isUnit_iff_constantCoeff, hf] at hu
    exact not_isUnit_zero hu
  refine ⟨⟨hX0, hnu X hcX, ?_⟩, ⟨hY0, hnu Y hcY, ?_⟩, ⟨mul_ne_zero hX0 hY0, hnu _ ?_, ?_⟩⟩
  · refine Dvd.intro (Y + X ^ 2) ?_
    unfold OMA.S_mo_416285.D
    rw [hXX, hYX]
    ring
  · refine Dvd.intro (Y * (1 + Y)) ?_
    unfold OMA.S_mo_416285.D
    rw [hXY, hYY]
    ring
  · rw [map_mul, hcX, zero_mul]
  · refine Dvd.intro (Y + X ^ 2 + Y * (1 + Y)) ?_
    unfold OMA.S_mo_416285.D
    rw [Derivation.leibniz, Derivation.leibniz, hXX, hXY, hYX, hYY]
    simp only [smul_eq_mul]
    ring
