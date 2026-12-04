import OMAStatements.S_mo_173567
import Mathlib

/-!
Counterexample: U = {(x, t) | |t| * (1 + x ^ 2) < 1}, whose fibers are the symmetric intervals
|t| < 1 / (1 + x ^ 2). It is open, contains the axis, has order-connected fibers and no uniform
neighbourhood of the axis. But at x = 0, t = 1/2, s = -1 the point (0, -1/2) lies in U, so
(φ 0 (1/2), -1) would have to lie in U, i.e. 1 + y ^ 2 < 1, impossible.
-/

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_173567.main) := by
  intro h
  have hopen : IsOpen {p : ℝ × ℝ | |p.2| * (1 + p.1 ^ 2) < 1} :=
    isOpen_lt (continuous_snd.abs.mul (continuous_const.add (continuous_fst.pow 2)))
      continuous_const
  have haxis : ∀ x : ℝ, (x, (0 : ℝ)) ∈ {p : ℝ × ℝ | |p.2| * (1 + p.1 ^ 2) < 1} := by
    intro x
    show |(0 : ℝ)| * (1 + x ^ 2) < 1
    rw [abs_zero, zero_mul]
    exact one_pos
  have hfib : ∀ x : ℝ, Set.OrdConnected
      {t : ℝ | (x, t) ∈ {p : ℝ × ℝ | |p.2| * (1 + p.1 ^ 2) < 1}} := by
    intro x
    refine ⟨fun a ha b hb c hc => ?_⟩
    have ha' : |a| * (1 + x ^ 2) < 1 := ha
    have hb' : |b| * (1 + x ^ 2) < 1 := hb
    show |c| * (1 + x ^ 2) < 1
    have hk : 0 ≤ 1 + x ^ 2 := by positivity
    have hm : |c| ≤ max |a| |b| := abs_le_max_abs_abs hc.1 hc.2
    rcases le_max_iff.mp hm with h1 | h1
    · exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right h1 hk) ha'
    · exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right h1 hk) hb'
  have hnoeps : ¬ ∃ ε : ℝ, 0 < ε ∧ ∀ x t : ℝ, |t| < ε →
      (x, t) ∈ {p : ℝ × ℝ | |p.2| * (1 + p.1 ^ 2) < 1} := by
    rintro ⟨ε, hε, hall⟩
    have hmem := hall (2 / ε) (ε / 2) (by rw [abs_of_pos (by positivity)]; linarith)
    have h2 : |ε / 2| * (1 + (2 / ε) ^ 2) < 1 := hmem
    rw [abs_of_pos (by positivity)] at h2
    have hxpos : 0 < 2 / ε := by positivity
    have hx : ε * (2 / ε) = 2 := mul_div_cancel₀ 2 hε.ne'
    have hsq : ε * (2 / ε) ^ 2 = 2 * (2 / ε) := by rw [sq, ← mul_assoc, hx]
    have h3 : ε / 2 + 2 / ε < 1 := by linarith
    have h4 : ε < 2 := by linarith
    have h5 : 2 / ε < 1 := by linarith
    nlinarith
  obtain ⟨φ, hφ⟩ := h {p : ℝ × ℝ | |p.2| * (1 + p.1 ^ 2) < 1} hopen haxis hfib hnoeps
  have hmem : ((0 : ℝ), (1 / 2 : ℝ)) ∈ {p : ℝ × ℝ | |p.2| * (1 + p.1 ^ 2) < 1} := by
    show |(1 / 2 : ℝ)| * (1 + (0 : ℝ) ^ 2) < 1
    rw [abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    norm_num
  have hr : ((0 : ℝ), (1 / 2 : ℝ) + -1) ∈ {p : ℝ × ℝ | |p.2| * (1 + p.1 ^ 2) < 1} := by
    show |(1 / 2 : ℝ) + -1| * (1 + (0 : ℝ) ^ 2) < 1
    rw [show (1 / 2 : ℝ) + -1 = -(1 / 2) by norm_num, abs_neg,
      abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    norm_num
  have hl := (hφ 0 (1 / 2) hmem (-1)).mpr hr
  have h3 : |(-1 : ℝ)| * (1 + (φ 0 (1 / 2)) ^ 2) < 1 := hl
  rw [abs_neg, abs_one, one_mul] at h3
  nlinarith [sq_nonneg (φ 0 (1 / 2))]
