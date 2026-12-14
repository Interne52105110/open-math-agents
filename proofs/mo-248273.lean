import OMAStatements.S_mo_248273
import Mathlib

/-!
Use a square-zero shear as the only nonzero differential.
Its image contains a nonzero closed vector while the mixed image vanishes.
-/

open OMA.S_mo_248273 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_248273.main) := by
  intro h
  let V := ULift ℝ
  let p : (V × V) →ₗ[ℝ] (V × V) :=
    { toFun := fun x => (x.2, 0)
      map_add' := by intro x y; simp
      map_smul' := by intro c x; simp }
  let D : DDbarData PUnit PUnit (V × V) (ULift ℝ) :=
    { dX := p
      partX := p
      partbX := 0
      dY := 0
      partY := 0
      partbY := 0
      pull := 0
      dX_eq := by simp
      dY_eq := by simp
      partX_sq := by apply LinearMap.ext; intro x; rfl
      partbX_sq := by simp
      partX_partbX := by simp
      partY_sq := by simp
      partbY_sq := by simp
      partY_partbY := by simp
      pull_d := by simp
      pull_part := by simp
      pull_partb := by simp }
  have hy : SatisfiesDDbar D.dY D.partY D.partbY := fun _ _ _ ⟨_, e⟩ => ⟨0, e⟩
  obtain ⟨x, hx⟩ := h _ _ _ _ D hy (1, 0) rfl rfl ⟨(0, 1), rfl⟩
  exact zero_ne_one (α := ℝ) (congrArg (fun z : V × V => z.1.down) hx)
