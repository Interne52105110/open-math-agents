import OMAStatements.S_mo_445329
import Mathlib

/-!
Since `S (S X) = X`, the map `R Y = (1/2) • Y` satisfies both hypotheses for `t = 1`.
The conclusion then says `A * B = B * A`, which fails for `A = E₀₀`, `B = E₀₁`
(compare the entry `(0, 1)`: `1/2` versus `0`).
-/

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_445329.main) := by
  intro h
  have hyp1 : ∀ X : OMA.S_mo_445329.H 2,
      (fun Y : OMA.S_mo_445329.H 2 => (1 / 2 : ℂ) • Y)
        (OMA.S_mo_445329.S (OMA.S_mo_445329.S X) + ((1 : ℝ) : ℂ) • X) = X := by
    intro X
    simp only [OMA.S_mo_445329.S, Matrix.conjTranspose_conjTranspose, Complex.ofReal_one, one_smul]
    rw [← two_smul ℂ X, smul_smul]
    norm_num
  have hyp2 : ∀ X : OMA.S_mo_445329.H 2,
      OMA.S_mo_445329.S (OMA.S_mo_445329.S
        ((fun Y : OMA.S_mo_445329.H 2 => (1 / 2 : ℂ) • Y) X))
        + ((1 : ℝ) : ℂ) • (fun Y : OMA.S_mo_445329.H 2 => (1 / 2 : ℂ) • Y) X = X := by
    intro X
    simp only [OMA.S_mo_445329.S, Matrix.conjTranspose_conjTranspose, Complex.ofReal_one, one_smul]
    rw [← add_smul]
    norm_num
  have h1 := h 2 (by norm_num) !![1, 0; 0, 0] 1 one_pos
    (fun Y : OMA.S_mo_445329.H 2 => (1 / 2 : ℂ) • Y) hyp1 hyp2 !![0, 1; 0, 0] 1
  have h2 := congrFun (congrFun h1 0) 1
  simp [OMA.S_mo_445329.left, Matrix.mul_apply, Fin.sum_univ_two] at h2
