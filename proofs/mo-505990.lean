import OMAStatements.S_mo_505990
import Mathlib

/-!
Since `f > 0`, `f * thetaX f = deriv f`, so the left side equals `2 f''/f^2` while the right side
equals `-2 f''/f^2`. The counterexample `f = 2 + sin` at `x = pi/2` gives `-2/9` versus `2/9`.
-/

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_505990.main) := by
  intro h
  have hpos : ∀ x, 0 < 2 + Real.sin x := fun x => by linarith [Real.neg_one_le_sin x]
  have hd : deriv (fun x => 2 + Real.sin x) = Real.cos := by
    rw [deriv_const_add', Real.deriv_sin]
  have hprod : (fun t => (2 + Real.sin t) * OMA.S_mo_505990.thetaX (fun x => 2 + Real.sin x) t)
      = Real.cos := by
    funext t
    simp only [OMA.S_mo_505990.thetaX]
    rw [hd]
    exact mul_div_cancel₀ _ (hpos t).ne'
  have h1 := h (fun x => 2 + Real.sin x) (contDiff_const.add Real.contDiff_sin)
    (fun x => by simp only [Real.sin_add_two_pi]) hpos (Real.pi / 2)
  simp only [OMA.S_mo_505990.codiffLee] at h1
  rw [hprod] at h1
  simp only [OMA.S_mo_505990.ddCtop, OMA.S_mo_505990.thetaX, hd, Real.deriv_cos',
    Real.sin_pi_div_two, Real.cos_pi_div_two] at h1
  norm_num at h1
