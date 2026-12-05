import OMAStatements.S_mo_259798
import Mathlib

/-!
Take the vector state x ↦ x 0 0. It is unital and completely positive, since
(star X * X).map ψ is Yᴴ * Y for Y (k, l) j := (X k j) l 0. The projection with all entries 1/2
has ψ value 1/2. The matrix units e₀₀ and e₁₁ are equivalent projections, but ψ e₀₀ = 1 and
ψ e₁₁ = 0, so no compatible rank function exists.
-/

open scoped ComplexOrder in
open OMA.S_mo_259798 in
theorem OMA.solution : type_of% @OMA.S_mo_259798.main := by
  have hs1 : star (!![1, 0; 0, 0] : A) = !![1, 0; 0, 0] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.star_apply]
  have hp1 : (!![1, 0; 0, 0] : A) * !![1, 0; 0, 0] = !![1, 0; 0, 0] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  have hs2 : star (!![0, 0; 0, 1] : A) = !![0, 0; 0, 1] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.star_apply]
  have hp2 : (!![0, 0; 0, 1] : A) * !![0, 0; 0, 1] = !![0, 0; 0, 1] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  have hv1 : star (!![0, 0; 1, 0] : A) * !![0, 0; 1, 0] = !![1, 0; 0, 0] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two,
      Matrix.star_apply]
  have hv2 : (!![0, 0; 1, 0] : A) * star !![0, 0; 1, 0] = !![0, 0; 0, 1] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two,
      Matrix.star_apply]
  have hsh : star (!![1 / 2, 1 / 2; 1 / 2, 1 / 2] : A) = !![1 / 2, 1 / 2; 1 / 2, 1 / 2] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.star_apply]
  have hph : (!![1 / 2, 1 / 2; 1 / 2, 1 / 2] : A) * !![1 / 2, 1 / 2; 1 / 2, 1 / 2] =
      !![1 / 2, 1 / 2; 1 / 2, 1 / 2] := by
    ext i j; fin_cases i <;> fin_cases j <;> norm_num [Matrix.mul_apply, Fin.sum_univ_two]
  refine ⟨Matrix.entryLinearMap ℂ ℂ 0 0, by simp, ?_, ⟨⟨_, hsh, hph⟩, ?_⟩, ?_⟩
  · intro n X
    let Y : Matrix (Fin n × Fin 2) (Fin n) ℂ :=
      Matrix.of fun kl j => (X kl.1 j) kl.2 0
    have hY : (star X * X).map (Matrix.entryLinearMap ℂ ℂ 0 0) = Y.conjTranspose * Y := by
      ext i j
      simp only [Matrix.map_apply, Matrix.entryLinearMap_apply, Matrix.mul_apply,
        Matrix.conjTranspose_apply, Matrix.star_apply, Matrix.sum_apply, Fintype.sum_prod_type,
        Matrix.of_apply, Y]
    rw [hY]
    exact Matrix.posSemidef_conjTranspose_mul_self Y
  · show (1 / 2 : ℂ) * (1 / 2) ≠ 1 / 2
    norm_num
  · rintro ⟨rk, h1, h0, h1'⟩
    have hA := h1 ⟨!![1, 0; 0, 0], hs1, hp1⟩ ⟨!![0, 0; 0, 1], hs2, hp2⟩
      ⟨!![0, 0; 1, 0], hv1, hv2⟩
    have hB := h1' ⟨!![1, 0; 0, 0], hs1, hp1⟩ rfl
    have hC := h0 ⟨!![0, 0; 0, 1], hs2, hp2⟩ rfl
    omega
