import OMAStatements.S_mo_346150
import Mathlib

/-! Take `Ω = ℝ` and `f` the indicator of `{0}`. A solution `u` would make `f` the derivative of
`deriv u` on `[0, 1]`; by Darboux's theorem `f` would take the value `1 / 2` on `(0, 1)`, where it
is `0`. -/

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_346150.main) := by
  intro h
  obtain ⟨u, hu⟩ := h Set.univ isOpen_univ isConnected_univ
    (fun x : ℝ => if x = 0 then (1 : ℝ) else 0)
  have hd : ∀ x ∈ Set.Icc (0 : ℝ) 1, HasDerivWithinAt (deriv u)
      ((fun x : ℝ => if x = 0 then (1 : ℝ) else 0) x) (Set.Icc (0 : ℝ) 1) x :=
    fun x _ => (hu x (Set.mem_univ x)).2.hasDerivWithinAt
  have ha : (1 / 2 : ℝ) < (fun x : ℝ => if x = 0 then (1 : ℝ) else 0) 0 := by
    show (1 / 2 : ℝ) < if (0 : ℝ) = 0 then (1 : ℝ) else 0
    rw [if_pos rfl]
    norm_num
  have hb : (fun x : ℝ => if x = 0 then (1 : ℝ) else 0) 1 < (1 / 2 : ℝ) := by
    show (if (1 : ℝ) = 0 then (1 : ℝ) else 0) < (1 / 2 : ℝ)
    rw [if_neg one_ne_zero]
    norm_num
  obtain ⟨c, hc, hc3⟩ := exists_hasDerivWithinAt_eq_of_lt_of_gt zero_le_one hd ha hb
  have hc0 : c ≠ 0 := hc.1.ne'
  have hc4 : (if c = 0 then (1 : ℝ) else 0) = 1 / 2 := hc3
  rw [if_neg hc0] at hc4
  norm_num at hc4
