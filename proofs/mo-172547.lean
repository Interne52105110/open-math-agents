import OMAStatements.S_mo_172547
import Mathlib

/-!
The constant function one is smooth and periodic, its Sobolev norm is one, and its derivative
vanishes, so every pairing in the supremum is zero. A positive constant would give `C ≤ 0`.
-/

theorem OMA.solution : type_of% @OMA.S_mo_172547.main := by
  rintro ⟨C, hC, h⟩
  have hu : OMA.S_mo_172547.SmoothPeriodic (fun _ : ℝ => (1 : ℝ)) :=
    ⟨contDiff_const, fun _ => rfl⟩
  have h1 : OMA.S_mo_172547.h1 (fun _ : ℝ => (1 : ℝ)) = 1 := by
    unfold OMA.S_mo_172547.h1
    simp
  have h2 : OMA.S_mo_172547.dualSize (fun _ : ℝ => (1 : ℝ)) ≤ 0 := by
    unfold OMA.S_mo_172547.dualSize
    apply Real.sSup_nonpos
    rintro a ⟨v, -, -, rfl⟩
    simp
  have h3 := h _ hu
  rw [h1] at h3
  linarith
