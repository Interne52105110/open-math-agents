import OMAStatements.S_mo_271750
import Mathlib

/-!
Compute the form in coordinates and test it against the four unit vectors.
Identify its orthogonal with the bilinear form orthogonal and apply
finite-dimensional duality. The last plane is cut out by two coordinates.
-/

open OMA.S_mo_271750 in
theorem OMA.solution : type_of% @OMA.S_mo_271750.main := by
  let B := Matrix.toBilin' sympJ
  have coord (u v : Fin 4 → ℂ) : sympForm u v =
      u 0 * v 3 + u 1 * v 2 - u 2 * v 1 - u 3 * v 0 := by
    simp [sympForm, sympJ, Matrix.mulVec, dotProduct, Fin.sum_univ_succ]
    ring
  have alt (u : Fin 4 → ℂ) : sympForm u u = 0 := by rw [coord]; ring
  have sep (u : Fin 4 → ℂ) (h : ∀ v, sympForm u v = 0) : u = 0 := by
    have h0 := h (Pi.single 0 1)
    have h1 := h (Pi.single 1 1)
    have h2 := h (Pi.single 2 1)
    have h3 := h (Pi.single 3 1)
    simp +decide [coord] at h0 h1 h2 h3
    funext i
    fin_cases i <;> simp [h0, h1, h2, h3]
  have eq (u v : Fin 4 → ℂ) : B u v = sympForm u v :=
    Matrix.toBilin'_apply' sympJ u v
  have ab : B.IsAlt := fun u => (eq u u).trans (alt u)
  have nd : B.Nondegenerate := by
    constructor
    · intro x hx
      exact sep x (fun y => (eq x y).symm.trans (hx y))
    · intro x hx
      exact sep x (fun y => (eq x y).symm.trans (ab.isRefl y x (hx y)))
  have orth (V : Submodule ℂ (Fin 4 → ℂ)) : sympOrth V = B.orthogonal V := by
    ext x
    change (∀ u ∈ V, sympForm u x = 0) ↔ ∀ u ∈ V, B u x = 0
    simp only [eq]
  refine ⟨?_, ?_, alt, sep, ?_, ?_⟩
  · apply Matrix.ext
    intro i j
    fin_cases i <;> fin_cases j <;> norm_num [sympJ]
  · apply Matrix.ext
    intro i j
    fin_cases i <;> fin_cases j <;>
      simp +decide [sympJ, Matrix.mul_apply, Fin.sum_univ_succ]
  · intro V
    simp only [orth]
    refine ⟨?_, LinearMap.BilinForm.orthogonal_orthogonal nd ab.isRefl V⟩
    have hdim := congrArg (fun W : Submodule ℂ (Fin 4 → ℂ) => Module.finrank ℂ W) (orth V)
    refine (congrArg (Module.finrank ℂ V + ·) hdim).trans ?_
    rw [LinearMap.BilinForm.finrank_orthogonal nd, Nat.add_sub_of_le V.finrank_le]
    simp
  · let V := Submodule.span ℂ ({Pi.single 0 (1 : ℂ), Pi.single 1 (1 : ℂ)} : Set (Fin 4 → ℂ))
    have e0 : Pi.single 0 (1 : ℂ) ∈ V := Submodule.subset_span (by simp)
    have e1 : Pi.single 1 (1 : ℂ) ∈ V := Submodule.subset_span (by simp)
    have cut (x : Fin 4 → ℂ) (hx : x ∈ V) : x 2 = 0 ∧ x 3 = 0 := by
      induction hx using Submodule.span_induction with
      | mem y hy =>
        rcases hy with rfl | hy
        · simp +decide
        · have e : y = Pi.single 1 1 := hy
          rw [e]
          simp +decide
      | zero => simp
      | add x y _ _ hx hy => simp [hx, hy]
      | smul a x _ hx => simp [hx]
    change sympOrth V = V
    apply le_antisymm
    · intro x hx
      change ∀ y ∈ V, sympForm y x = 0 at hx
      have h3 := hx _ e0
      have h2 := hx _ e1
      simp +decide [coord] at h3 h2
      have ex : x = x 0 • Pi.single 0 (1 : ℂ) + x 1 • Pi.single 1 (1 : ℂ) := by
        funext i
        fin_cases i <;> simp +decide [h2, h3]
      rw [ex]
      exact V.add_mem (V.smul_mem _ e0) (V.smul_mem _ e1)
    · intro x hx y hy
      simp [coord, cut x hx, cut y hy]
