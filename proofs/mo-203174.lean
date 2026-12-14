import OMAStatements.S_mo_203174
import Mathlib

/-!
Each generator is a commutator. Conversely the discrepancy between the two orders of multiplication is a quotient of two generators.
-/

open OMA.S_mo_203174 SemidirectProduct in
theorem OMA.solution : type_of% @OMA.S_mo_203174.main := by
  intro X Γ _ _ φ
  rw [_root_.commutator_def]
  apply le_antisymm
  · rw [Subgroup.map_le_iff_le_comap]
    rw [augSubgroup, Subgroup.closure_le]
    rintro _ ⟨g, x, rfl⟩
    change inl (φ g x * x⁻¹) ∈ (⁅(⊤ : Subgroup (X ⋊[φ] Γ)), ⊤⁆ : Subgroup (X ⋊[φ] Γ))
    rw [map_mul, inl_aut, map_inv, map_inv]
    exact Subgroup.commutator_mem_commutator (Subgroup.mem_top _) (Subgroup.mem_top _)
  · apply Subgroup.commutator_le.mpr
    intro a _ b _
    have gen (g : Γ) (x : X) : φ g x * x⁻¹ ∈ augSubgroup φ :=
      Subgroup.subset_closure ⟨g, x, rfl⟩
    refine ⟨_, (augSubgroup φ).div_mem (gen a.right b.left) (gen b.right a.left), ?_⟩
    rw [commutatorElement_def, mul_assoc (a * b), ← mul_inv_rev, eq_mul_inv_iff_mul_eq]
    ext
    · simp only [mul_left, left_inl, right_inl, map_one, MulAut.one_apply]
      rw [div_mul_eq_mul_div, div_eq_iff_eq_mul, mul_comm a.left (φ a.right b.left),
        mul_comm (φ b.right a.left) a.left⁻¹]
      simp [mul_assoc]
    · change 1 * (b.right * a.right) = a.right * b.right
      rw [one_mul, mul_comm]