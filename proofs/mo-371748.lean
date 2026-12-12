import OMAStatements.S_mo_371748
import Mathlib

/-!
Use the group algebra lifting equivalence. Extend intertwining from
single terms by linear induction and recover it at coefficient one.
-/

theorem OMA.solution : type_of% @OMA.S_mo_371748.main := by
  constructor
  · intro k G V _ _ _ _
    exact ⟨MonoidAlgebra.lift k (V →ₗ[k] V) G⟩
  · intro k G V W _ _ _ _ _ _ ρV ρW f
    constructor
    · intro h a
      induction a using MonoidAlgebra.induction_linear with
      | zero => simp
      | add x y hx hy =>
        rw [map_add, map_add, LinearMap.comp_add, LinearMap.add_comp, hx, hy]
      | single g r =>
        ext v
        have hv := LinearMap.congr_fun (h g) v
        simp only [LinearMap.comp_apply] at hv
        simp only [MonoidAlgebra.lift_single, LinearMap.comp_apply,
          LinearMap.smul_apply, map_smul, hv]
    · intro h g
      simpa only [MonoidAlgebra.lift_single, one_smul] using h (MonoidAlgebra.single g 1)
