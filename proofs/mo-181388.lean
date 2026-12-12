import OMAStatements.S_mo_181388
import Mathlib

/-!
Compare the weighted quantity at the two endpoints. Complete the square and
translate the real Gaussian integral, then clear positive denominators.
-/

open OMA.S_mo_181388 MeasureTheory in
theorem OMA.solution : type_of% @OMA.S_mo_181388.main := by
  constructor
  · intro Q r s h hr hrs hs
    have hp := hr.trans_le hrs
    have h₁ := h ⟨hp,hs⟩ ⟨zero_lt_one,le_rfl⟩ hs
    have h₂ := h ⟨hr,hrs.trans hs⟩ ⟨hp,hs⟩ hrs
    dsimp at h₁ h₂
    constructor
    · rw [add_comm, ← le_sub_iff_add_le, div_le_iff₀ (by positivity)]
      linarith
    · rw [← sub_le_iff_le_add', div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
      linarith
  · intro a r x ha ha' hr hr'
    let d := 1 - 2 * a * (1 - r ^ 2)
    have hd : 0 < d := by unfold d; nlinarith [mul_pos ha (sq_pos_of_pos hr)]
    let s := Real.sqrt (1 - r ^ 2)
    have hs : s ^ 2 = 1 - r ^ 2 := Real.sq_sqrt (by nlinarith)
    constructor
    · let t := 2 * a * r * x * s / d
      have e (y : ℝ) : Real.exp (a * (r * x + s * y)^2) * Real.exp (-(y^2)/2) =
          Real.exp (a * r^2 * x^2 / d) * Real.exp (-(d/2) * (y - t)^2) := by
        rw [← Real.exp_add, ← Real.exp_add]
        congr 1
        unfold t
        field_simp
        have hd' : d = 1 - 2 * a * s ^ 2 := by rw [hs]
        rw [hd']
        ring1
      change 1 / Real.sqrt (2 * Real.pi) * (∫ y : ℝ,
        Real.exp (a * (r * x + s * y)^2) * Real.exp (-(y^2)/2)) =
        1 / Real.sqrt d * Real.exp (a * r^2 * x^2 / d)
      simp_rw [e]
      rw [integral_const_mul, integral_sub_right_eq_self
        (fun y : ℝ => Real.exp (-(d/2) * y^2)) t, integral_gaussian,
        show Real.pi / (d / 2) = (2 * Real.pi) / d by field_simp,
        Real.sqrt_div (by positivity)]
      field_simp
    · intro q
      change q * (a * r^2 / d) < 1 / 2 ↔ _
      rw [← mul_div_assoc, div_lt_div_iff₀ hd (by norm_num),
        ← sub_lt_iff_lt_add', lt_div_iff₀ (by positivity)]
      unfold d
      constructor <;> intro h <;> linarith
