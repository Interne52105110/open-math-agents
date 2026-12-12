import OMAStatements.S_mo_463332
import Mathlib

/-!
The first column determines every commuting matrix. Recover this column
from the sum and difference of the two evaluations using the inverse of twice v.
-/

open OMA.S_mo_463332 in
theorem OMA.solution : type_of% @OMA.S_mo_463332.main := by
  intro k _ u
  have h (g : Matrix (Fin 2) (Fin 2) k) (hg : g * kostant u = kostant u * g) :
      g = centMat u (g 0 0) (g 1 0) := by
    have h₁ := congrArg (fun M : Matrix (Fin 2) (Fin 2) k => M 0 0) hg
    have h₂ := congrArg (fun M : Matrix (Fin 2) (Fin 2) k => M 1 0) hg
    simp [kostant, Matrix.mul_apply, Fin.sum_univ_two] at h₁ h₂
    ext i j
    fin_cases i <;> fin_cases j <;> simp [centMat, h₁, h₂, mul_comm]
  have hc (a b : k) : centMat u a b * kostant u = kostant u * centMat u a b := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [centMat, kostant, Matrix.mul_apply, Fin.sum_univ_two, mul_comm]
  have hd (a b : k) : (centMat u a b).det = a ^ 2 - b ^ 2 * u := by
    simp [centMat, Matrix.det_fin_two]
    ring
  refine ⟨?_, ?_, hd, ?_⟩
  · intro g
    exact ⟨fun hg => ⟨_, _, h g hg⟩, by rintro ⟨a,b,rfl⟩; exact hc a b⟩
  · intro f g hf hg
    rw [h f hf, h g hg]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [centMat, Matrix.mul_apply, Fin.sum_univ_two] <;> ring
  intro v hu hv S φ
  obtain ⟨w, hw⟩ := hv
  let d := (↑w⁻¹ : k)
  have hi : 2 * v * d = 1 := by rw [← hw]; exact w.mul_inv
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
  · intro f g he
    have h₁ := congrArg Prod.fst he
    have h₂ := congrArg Prod.snd he
    dsimp [φ] at h₁ h₂
    have ha : f.val 0 0 = g.val 0 0 := by
      linear_combination v * d * h₁ + v * d * h₂ - (f.val 0 0 - g.val 0 0) * hi
    have hb : f.val 1 0 = g.val 1 0 := by
      linear_combination d * h₁ - d * h₂ - (f.val 1 0 - g.val 1 0) * hi
    apply Subtype.ext
    exact (h _ f.property).trans ((congrArg₂ (centMat u) ha hb).trans (h _ g.property).symm)
  · rintro ⟨a,b⟩
    refine ⟨⟨_, hc ((a+b)*v*d) ((a-b)*d)⟩, ?_⟩
    apply Prod.ext
    · change (a+b)*v*d + (a-b)*d*v = a
      linear_combination a * hi
    · change (a+b)*v*d - (a-b)*d*v = b
      linear_combination b * hi
  · intro f g
    apply Prod.ext <;> dsimp [φ] <;> rw [h _ f.property, h _ g.property] <;>
      simp [centMat, Matrix.mul_apply, Fin.sum_univ_two, hu] <;> ring
  · intro g
    rw [← IsUnit.mul_iff]
    apply iff_of_eq
    apply congrArg IsUnit
    dsimp [φ]
    rw [h _ g.property, hd]
    simp [centMat, hu]
    ring
