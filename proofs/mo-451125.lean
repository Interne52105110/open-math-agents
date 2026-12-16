import OMAStatements.S_mo_451125
import Mathlib

/-!
At the identity base matrix, the image of the involution (-1,1) must square
to the identity. Its prescribed scalar multiple has incompatible determinant.
-/

open OMA.S_mo_451125 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_451125.main) := by
  intro H
  obtain ⟨h, _, _, hl⟩ := H 1 (by simp)
  let z : DelignePoints := (-1, 1)
  obtain ⟨c, hc⟩ := hl z
  have he : (h z : Matrix (Fin 2) (Fin 2) ℂ) = (c : ℂ) • rotationRep z := by
    simpa [Matrix.map_one] using hc
  have hd := (h z).property
  change (h z : Matrix (Fin 2) (Fin 2) ℂ).det = 1 at hd
  rw [he, Matrix.det_smul] at hd
  have hz : z * z = 1 := by simp [z]
  have hs : (h z : Matrix (Fin 2) (Fin 2) ℂ) * (h z : Matrix (Fin 2) (Fin 2) ℂ) = 1 := by
    change ((h z * h z : Matrix.SpecialLinearGroup (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ) = 1
    rw [← map_mul, hz, map_one]
    rfl
  rw [he] at hs
  have ha := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ => M 0 0) hs
  norm_num [rotationRep, z, Matrix.det_fin_two, Matrix.mul_apply, Fin.sum_univ_two] at ha hd
  rw [← sq, mul_pow, Complex.I_sq] at ha
  apply one_ne_zero (α := ℂ)
  linear_combination -(1 / 2 : ℂ) * ha - (1 / 2 : ℂ) * hd
