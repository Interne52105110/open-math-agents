import OMAStatements.S_arxiv_2402_02638
import Mathlib

/-!
Conjugation by the unit `M` is a continuous linear automorphism of the matrix space, so it
commutes with the (unconditional) `tsum`, with no summability hypothesis needed. Moreover
`(M * J * M⁻¹) ^ n = M * J ^ n * M⁻¹` (`Units.conj_pow`) and conjugation commutes with scalars.
-/

theorem OMA.solution : type_of% @OMA.S_arxiv_2402_02638.main := by
  intro m β ν _ _ _ M J Z hZ
  subst hZ
  let e : Matrix (Fin m) (Fin m) ℂ ≃L[ℂ] Matrix (Fin m) (Fin m) ℂ :=
    { toFun := fun X => (M : Matrix (Fin m) (Fin m) ℂ) * X * (↑(M⁻¹) : Matrix (Fin m) (Fin m) ℂ)
      invFun := fun X => (↑(M⁻¹) : Matrix (Fin m) (Fin m) ℂ) * X * (M : Matrix (Fin m) (Fin m) ℂ)
      map_add' := fun X Y => by simp only [Matrix.mul_add, Matrix.add_mul]
      map_smul' := fun c X => by simp
      left_inv := fun X => by simp [mul_assoc]
      right_inv := fun X => by simp [mul_assoc]
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  have he : ∀ X, e X = (M : Matrix (Fin m) (Fin m) ℂ) * X * (↑(M⁻¹) : Matrix (Fin m) (Fin m) ℂ) :=
    fun _ => rfl
  unfold OMA.S_arxiv_2402_02638.mittagLeffler
  rw [← he (∑' n : ℕ, (Complex.Gamma (↑((n : ℝ) * β + ν)))⁻¹ • J ^ n), e.map_tsum]
  refine tsum_congr fun n => ?_
  rw [he, Units.conj_pow, Matrix.mul_smul, Matrix.smul_mul]
