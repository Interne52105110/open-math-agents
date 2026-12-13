import OMAStatements.S_mo_486565
import Mathlib

/-!
Use the linear isometry attached to measure-preserving precomposition.
Composition reverses the order of translations, and the inverse acts by the inverse element.
-/

open OMA.S_mo_486565 MeasureTheory in
theorem OMA.solution : type_of% @OMA.S_mo_486565.main := by
  intro G _ _ _ μ _
  let U (g : G) : Lp ℂ 2 μ →ₗᵢ[ℂ] Lp ℂ 2 μ :=
    Lp.compMeasurePreservingₗᵢ ℂ _ (measurePreserving_mul_left μ g⁻¹)
  have ho (f : Lp ℂ 2 μ) : leftReg μ 1 f = f := by
    unfold leftReg
    simp only [inv_one, one_mul]
    exact Lp.compMeasurePreserving_id_apply f
  have hm (g h : G) (f : Lp ℂ 2 μ) :
      leftReg μ (g * h) f = leftReg μ g (leftReg μ h f) := by
    unfold leftReg
    rw [← Lp.compMeasurePreserving_comp_apply]
    simp only [Function.comp_def, mul_inv_rev, mul_assoc]
  refine ⟨ho, hm, fun g c f => (U g).map_smul c f, fun g f k => (U g).map_add f k,
    fun g f k => (U g).inner_map_map f k, ?_⟩
  intro g
  refine ⟨(U g).injective, fun f => ⟨leftReg μ g⁻¹ f, ?_⟩⟩
  rw [← hm, mul_inv_cancel, ho]
