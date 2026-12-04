import OMAStatements.S_mo_323628
import Mathlib

/-!
At a boundary point both fields are differentiable, so the Jacobian, the strain and hence the
Navier operator of `u - z` are the differences of those of `u` and `z`. Since `u` satisfies the
homogeneous conditions, the boundary data of `u - z` are the negatives of those of `z`, and one
vanishes exactly when the other does.
-/

open OMA.S_mo_323628 in
theorem OMA.solution : type_of% @OMA.S_mo_323628.main := by
  intro Ω α n τ u z _ hu hz hBC
  have hJ : ∀ x ∈ frontier Ω, jacobian (u - z) x = jacobian u x - jacobian z x := by
    intro x hx
    ext i j
    simp only [jacobian, Matrix.sub_apply]
    rw [fderiv_sub (hu x hx) (hz x hx)]
    rfl
  have hS : ∀ x ∈ frontier Ω, strain (u - z) x = strain u x - strain z x := by
    intro x hx
    simp only [strain, hJ x hx, Matrix.transpose_sub]
    module
  have hN : ∀ x ∈ frontier Ω, ∀ a b : Vec,
      navier α (u - z) x a b = navier α u x a b - navier α z x a b := by
    intro x hx a b
    simp only [navier, hS x hx, Matrix.sub_mulVec, sub_dotProduct, Pi.sub_apply]
    ring
  have h1 : ∀ x ∈ frontier Ω, (u - z) x ⬝ᵥ n x = -(z x ⬝ᵥ n x) ∧
      navier α (u - z) x (n x) (τ x) = -navier α z x (n x) (τ x) := by
    intro x hx
    obtain ⟨hb1, hb2⟩ := hBC x hx
    constructor
    · rw [Pi.sub_apply, sub_dotProduct, hb1, zero_sub]
    · rw [hN x hx, hb2, zero_sub]
  refine ⟨h1, ?_, ?_⟩
  · intro h x hx
    obtain ⟨e1, e2⟩ := h1 x hx
    obtain ⟨g1, g2⟩ := h x hx
    exact ⟨neg_eq_zero.mp (e1.symm.trans g1), neg_eq_zero.mp (e2.symm.trans g2)⟩
  · intro h x hx
    obtain ⟨e1, e2⟩ := h1 x hx
    obtain ⟨g1, g2⟩ := h x hx
    exact ⟨e1.trans (neg_eq_zero.mpr g1), e2.trans (neg_eq_zero.mpr g2)⟩
