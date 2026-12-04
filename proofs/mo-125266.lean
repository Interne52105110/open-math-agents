import OMAStatements.S_mo_125266
import Mathlib

/-!
Dotting with a basis vector reads off a coordinate, so (1) is a reindexing and (2) is the skew
symmetry. Bilinearity and alternation give `R u v w = area u v • R e₀ e₁ w`, and (3), (4) are
then direct computations of the two off-diagonal entries.
-/

open OMA.S_mo_125266 in
theorem OMA.solution : type_of% @OMA.S_mo_125266.main := by
  have hA : ∀ (w : V) (j : Fin 2), dotProduct w (e j) = w j := by
    intro w j
    simp [dotProduct, e]
  intro C u v
  have hu : u = u 0 • e 0 + u 1 • e 1 := by
    funext j
    fin_cases j <;> simp [e]
  have hv : v = v 0 • e 0 + v 1 • e 1 := by
    funext j
    fin_cases j <;> simp [e]
  have key : ∀ w, C.R u v w = area u v • C.R (e 0) (e 1) w := by
    intro w
    have h1 := C.linear₁ (u 0) (u 1) (e 0) (e 1) v w
    rw [← hu] at h1
    have h20 := C.linear₂ (v 0) (v 1) (e 0) (e 0) (e 1) w
    have h21 := C.linear₂ (v 0) (v 1) (e 1) (e 0) (e 1) w
    rw [← hv] at h20 h21
    have h3 := C.alternate ((1:ℝ) • e 0 + (1:ℝ) • e 1) w
    rw [C.linear₁, C.linear₂, C.linear₂] at h3
    have a0 := C.alternate (e 0) w
    have a1 := C.alternate (e 1) w
    funext i
    have g1 := congrFun h1 i
    have g20 := congrFun h20 i
    have g21 := congrFun h21 i
    have g3 := congrFun h3 i
    have b0 := congrFun a0 i
    have b1 := congrFun a1 i
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at g1 g20 g21 g3 b0 b1 ⊢
    simp only [area]
    linear_combination g1 + u 0 * g20 + u 1 * g21 + u 1 * v 0 * g3
      + (u 0 * v 0 - u 1 * v 0) * b0 + (u 1 * v 1 - u 1 * v 0) * b1
  have s : C.R u v (e 0) 1 = -C.R u v (e 1) 0 := by
    have := C.skew u v (e 0) (e 1)
    rwa [hA, hA] at this
  have k : C.R u v (e 1) 0 = area u v * gaussian C := by
    rw [key, Pi.smul_apply, smul_eq_mul, gaussian]
  refine ⟨?_, ?_, ?_, ?_⟩
  · ext i j
    simp only [pairingMatrix, outputMatrix, Matrix.transpose_apply, hA]
  · ext i j
    simp only [pairingMatrix, outputMatrix, Matrix.neg_apply]
    rw [C.skew, hA]
  · simp only [pf, Matrix.smul_apply, smul_eq_mul, pairingMatrix, hA]
    rw [s, k]
    ring
  · simp only [pf, Matrix.smul_apply, smul_eq_mul, outputMatrix]
    rw [s, k]
    ring
