import OMAStatements.S_mo_420860
import Mathlib

/-!
Differentiate the first projection and the restriction to a vertical slice.
The product basis then exhibits a block triangular matrix.
-/

open OMA.S_mo_420860 in
theorem OMA.solution : type_of% @OMA.S_mo_420860.main := by
  have factor : (∀ (m f : ℕ)
      (ψ : (Fin m → ℝ) → (Fin m → ℝ))
      (g : (Fin m → ℝ) → (Fin f → ℝ) → (Fin f → ℝ))
      (x : Fin m → ℝ) (y : Fin f → ℝ)
      (L : ((Fin m → ℝ) × (Fin f → ℝ)) →L[ℝ] ((Fin m → ℝ) × (Fin f → ℝ)))
      (A : (Fin m → ℝ) →L[ℝ] (Fin m → ℝ))
      (D : (Fin f → ℝ) →L[ℝ] (Fin f → ℝ)),
      HasFDerivAt (fun p : (Fin m → ℝ) × (Fin f → ℝ) => (ψ p.1, g p.1 p.2)) L (x, y) →
      HasFDerivAt ψ A x →
      HasFDerivAt (g x) D y →
      LinearMap.det L.toLinearMap =
        LinearMap.det A.toLinearMap * LinearMap.det D.toLinearMap) := by
    intro m f ψ g x y L A D hL hA hD
    have proj : HasFDerivAt Prod.fst (ContinuousLinearMap.fst ℝ (Fin m → ℝ) (Fin f → ℝ))
        (x, y) := hasFDerivAt_fst
    have chain := hA.comp (x, y) proj
    have heq := hL.fst.unique chain
    have top (v : (Fin m → ℝ) × (Fin f → ℝ)) : (L v).1 = A v.1 :=
      DFunLike.congr_fun heq v
    have bot (w : Fin f → ℝ) : (L (0, w)).2 = D w :=
      DFunLike.congr_fun ((hL.snd.comp y (hasFDerivAt_prodMk_right (𝕜 := ℝ) x y)).unique hD) w
    let b := Pi.basisFun ℝ (Fin m)
    let c := Pi.basisFun ℝ (Fin f)
    let B := b.prod c
    let M := LinearMap.toMatrix B B L.toLinearMap
    let C : Matrix (Fin f) (Fin m) ℝ := fun i j => M (.inr i) (.inl j)
    have mat : M = Matrix.fromBlocks (LinearMap.toMatrix b b A.toLinearMap) 0
        C (LinearMap.toMatrix c c D.toLinearMap) := by
      ext i j
      cases i <;> cases j
      · rename_i i j
        change M (.inl i) (.inl j) = LinearMap.toMatrix b b A.toLinearMap i j
        simp [M, B, LinearMap.toMatrix_apply, top]
      · rename_i i j
        change M (.inl i) (.inr j) = 0
        simp [M, B, LinearMap.toMatrix_apply, top]
      · rfl
      · rename_i i j
        have hj : B (.inr j) = (0, c j) := Prod.ext (by simp [B]) (by simp [B])
        change M (.inr i) (.inr j) = LinearMap.toMatrix c c D.toLinearMap i j
        unfold M
        rw [LinearMap.toMatrix_apply, hj, LinearMap.toMatrix_apply]
        change c.repr (L (0, c j)).2 i = c.repr (D (c j)) i
        rw [bot]
    rw [← LinearMap.det_toMatrix B, show LinearMap.toMatrix B B L.toLinearMap = _ from mat]
    exact (Matrix.det_fromBlocks_zero₁₂ (LinearMap.toMatrix b b A.toLinearMap) C
      (LinearMap.toMatrix c c D.toLinearMap)).trans
        (congrArg₂ (· * ·) (LinearMap.det_toMatrix b A.toLinearMap)
          (LinearMap.det_toMatrix c D.toLinearMap))
  refine ⟨factor, ?_⟩
  intro m f ι ψ g x y L A D hL hA hD
  have eqn (i : ι) := factor m f (ψ i) (g i) (x i) (y i) (L i) (A i) (D i)
    (hL i) (hA i) (hD i)
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨a, d⟩ i
    rw [eqn]
    exact mul_pos (a i) (d i)
  · rintro ⟨a, l⟩ i
    exact pos_of_mul_pos_right ((eqn i) ▸ l i : 0 < LinearMap.det (A i).toLinearMap *
      LinearMap.det (D i).toLinearMap) (a i).le
  · rintro ⟨l, d⟩ i
    exact pos_of_mul_pos_left ((eqn i) ▸ l i : 0 < LinearMap.det (A i).toLinearMap *
      LinearMap.det (D i).toLinearMap) (d i).le
