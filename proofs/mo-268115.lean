import OMAStatements.S_mo_268115
import Mathlib

/-!
Counterexample with n = 2: J v x = v 0 * (1 + x) + v 1 * (1 - x) is injective, S = diag(1, 0)
is positive semidefinite, u = (1, 1) gives the constant function 2, but for t = π the matrix
exp(i π S) = diag(-1, 1) sends u to (-1, 1), whose image x ↦ -2x is not radial.
-/

open scoped ComplexOrder in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_268115.main) := by
  intro h
  let J : (Fin 2 → ℂ) →ₗ[ℂ] (ℝ → ℂ) :=
    { toFun := fun v x => v 0 * (1 + (x : ℂ)) + v 1 * (1 - (x : ℂ))
      map_add' := by
        intro v w
        funext x
        simp only [Pi.add_apply]
        ring
      map_smul' := by
        intro c v
        funext x
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
        ring }
  have hJ : Function.Injective J := by
    rw [injective_iff_map_eq_zero]
    intro v hv
    have h1 : v 0 * (1 + ((1 : ℝ) : ℂ)) + v 1 * (1 - ((1 : ℝ) : ℂ)) = 0 := congrFun hv 1
    have h2 : v 0 * (1 + ((-1 : ℝ) : ℂ)) + v 1 * (1 - ((-1 : ℝ) : ℂ)) = 0 := congrFun hv (-1)
    norm_num at h1 h2
    funext i
    fin_cases i
    exacts [h1, h2]
  have hS : (Matrix.diagonal (![1, 0] : Fin 2 → ℂ)).PosSemidef := by
    apply Matrix.PosSemidef.diagonal
    intro i
    fin_cases i
    exacts [zero_le_one, le_refl 0]
  have hu : OMA.S_mo_268115.Radial (J ![1, 1]) := by
    intro x y _
    change (1 : ℂ) * (1 + (x : ℂ)) + 1 * (1 - (x : ℂ)) = 1 * (1 + (y : ℂ)) + 1 * (1 - (y : ℂ))
    ring
  have hE : NormedSpace.exp (((Real.pi : ℂ) * Complex.I) • Matrix.diagonal (![1, 0] : Fin 2 → ℂ))
      = Matrix.diagonal ![-1, 1] := by
    rw [← Matrix.diagonal_smul, Matrix.exp_diagonal, Pi.exp_def, ← Complex.exp_eq_exp_ℂ]
    congr 1
    funext i
    fin_cases i
    · simp [Complex.exp_pi_mul_I]
    · simp
  have hv : (Matrix.diagonal (![-1, 1] : Fin 2 → ℂ)).mulVec ![1, 1] = ![-1, 1] := by
    funext i
    fin_cases i <;> simp [Matrix.mulVec_diagonal]
  have hrad := h 2 J hJ _ hS _ hu Real.pi 1 (-1) (by simp)
  rw [hE, hv] at hrad
  change (-1 : ℂ) * (1 + ((1 : ℝ) : ℂ)) + 1 * (1 - ((1 : ℝ) : ℂ))
    = (-1) * (1 + ((-1 : ℝ) : ℂ)) + 1 * (1 - ((-1 : ℝ) : ℂ)) at hrad
  norm_num at hrad
