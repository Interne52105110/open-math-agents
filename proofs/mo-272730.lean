import OMAStatements.S_mo_272730
import Mathlib

/-!
Write the cusp as `y ↦ |y 0| • e` with `e = ![1, 0, 0, 0]`. Continuity is clear. Restricting to the
diagonal and taking coordinate `0` would make `|·|` differentiable at `0`, which is false. Away from
`y 0 = 0` the map is differentiable with derivative `L.smulRight e`, whose matrix has a zero row
(row `1`), hence zero determinant.
-/

theorem OMA.solution : type_of% @OMA.S_mo_272730.main := by
  have hc : OMA.S_mo_272730.cusp =
      fun y : Fin 4 → ℝ => |y 0| • (![1, 0, 0, 0] : Fin 4 → ℝ) := by
    funext y
    simp [OMA.S_mo_272730.cusp]
  rw [hc]
  refine ⟨(continuous_abs.comp (continuous_apply 0)).smul continuous_const, ?_, ?_⟩
  · intro hd
    have hg : DifferentiableAt ℝ (fun t : ℝ => (fun _ : Fin 4 => t)) 0 :=
      differentiableAt_pi.2 (fun _ => differentiableAt_id)
    have h2 := hd.comp (0 : ℝ) hg
    have h3 := (differentiableAt_apply (𝕜 := ℝ) (0 : Fin 4) _).comp
      (0 : ℝ) h2
    have h1 : DifferentiableAt ℝ
        (fun t : ℝ => (|t| • (![1, 0, 0, 0] : Fin 4 → ℝ)) 0) 0 := h3
    have heq : (abs : ℝ → ℝ) = fun t : ℝ => (|t| • (![1, 0, 0, 0] : Fin 4 → ℝ)) 0 := by
      funext t
      simp
    apply not_differentiableAt_abs_zero
    rw [heq]
    exact h1
  · intro x hx
    have hd0 : DifferentiableAt ℝ (fun y : Fin 4 → ℝ => |y 0|) x :=
      (differentiableAt_apply 0 x).abs hx
    have hF := hd0.hasFDerivAt.smul_const (![1, 0, 0, 0] : Fin 4 → ℝ)
    refine ⟨hF.differentiableAt, ?_⟩
    rw [hF.fderiv]
    apply Matrix.det_eq_zero_of_row_eq_zero 1
    intro j
    simp
