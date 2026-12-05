import OMAStatements.S_mo_68137
import Mathlib

/-!
Every vector is computed explicitly: second e = (0,-e,e), firstSub e = classical e = (0,-e,0),
modified e = (0,-e/2,-e/2). All dot products are then polynomial identities in e, and the
angle bounds reduce to e^2 / (2 (1 + e^2)) <= e^2. For the second part take e = min 1 δ / 2.
-/

open OMA.S_mo_68137 in
theorem OMA.solution : type_of% @OMA.S_mo_68137.main := by
  have p1 : ∀ e : ℝ, 0 < e →
      second e = ![0,-e,e] ∧ classical e = ![0,-e,0] ∧
      modified e = ![0,-e/2,-e/2] ∧
      second e ≠ 0 ∧ classical e ≠ 0 ∧ modified e ≠ 0 ∧
      angleError (second e) (classical e) = 1/2 ∧
      dot (second e) (modified e) = 0 ∧
      angleError (a e) (second e) ≤ e^2 ∧
      angleError (a e) (modified e) ≤ e^2 := by
    intro e he
    have hab : dot (a e) (b e) = 1 := by
      show 1 * 1 + e * 0 + 0 * e = (1:ℝ)
      ring
    have hac : dot (a e) c = 1 := by
      show 1 * 1 + e * 0 + 0 * 0 = (1:ℝ)
      ring
    have hs : second e = ![0,-e,e] := by
      unfold second
      rw [hab]
      funext i
      fin_cases i
      · show (1:ℝ) - 1 / 1 * 1 = 0
        ring
      · show (0:ℝ) - 1 / 1 * e = -e
        ring
      · show e - 1 / 1 * 0 = e
        ring
    have hf : firstSub e = ![0,-e,0] := by
      unfold firstSub
      rw [hac]
      funext i
      fin_cases i
      · show (1:ℝ) - 1 / 1 * 1 = 0
        ring
      · show (0:ℝ) - 1 / 1 * e = -e
        ring
      · show (0:ℝ) - 1 / 1 * 0 = 0
        ring
    have hsc : dot (second e) c = 0 := by
      rw [hs]
      show 0 * 1 + (-e) * 0 + e * 0 = (0:ℝ)
      ring
    have hss : dot (second e) (second e) = 2 * e^2 := by
      rw [hs]
      show 0 * 0 + (-e) * (-e) + e * e = 2 * e^2
      ring
    have hsf : dot (second e) (firstSub e) = e^2 := by
      rw [hs, hf]
      show 0 * 0 + (-e) * (-e) + e * 0 = e^2
      ring
    have hff : dot (firstSub e) (firstSub e) = e^2 := by
      rw [hf]
      show 0 * 0 + (-e) * (-e) + 0 * 0 = e^2
      ring
    have hcf : classical e = firstSub e := by
      unfold classical
      rw [hsc, zero_div, zero_smul, sub_zero]
    have hc : classical e = ![0,-e,0] := hcf.trans hf
    have hhalf : e^2 / (2 * e^2) = 1/2 := by
      rw [div_eq_iff (by positivity)]
      ring
    have hm : modified e = ![0,-e/2,-e/2] := by
      unfold modified
      rw [hsf, hss, hhalf, hf, hs]
      funext i
      fin_cases i
      · show (0:ℝ) - 1 / 2 * 0 = 0
        ring
      · show -e - 1 / 2 * (-e) = -e / 2
        ring
      · show (0:ℝ) - 1 / 2 * e = -e / 2
        ring
    have haa : dot (a e) (a e) = 1 + e^2 := by
      show 1 * 1 + e * e + 0 * 0 = 1 + e^2
      ring
    have has : dot (a e) (second e) = -e^2 := by
      rw [hs]
      show 1 * 0 + e * (-e) + 0 * e = -e^2
      ring
    have ham : dot (a e) (modified e) = -e^2 / 2 := by
      rw [hm]
      show 1 * 0 + e * (-e / 2) + 0 * (-e / 2) = -e^2 / 2
      ring
    have hmm : dot (modified e) (modified e) = e^2 / 2 := by
      rw [hm]
      show 0 * 0 + (-e / 2) * (-e / 2) + (-e / 2) * (-e / 2) = e^2 / 2
      ring
    have hsm : dot (second e) (modified e) = 0 := by
      rw [hs, hm]
      show 0 * 0 + (-e) * (-e / 2) + e * (-e / 2) = (0:ℝ)
      ring
    refine ⟨hs, hc, hm, ?_, ?_, ?_, ?_, hsm, ?_, ?_⟩
    · rw [hs]
      intro h
      have h1 : e = 0 := congrFun h 2
      linarith
    · rw [hc]
      intro h
      have h1 : -e = 0 := congrFun h 1
      linarith
    · rw [hm]
      intro h
      have h1 : -e / 2 = 0 := congrFun h 1
      linarith
    · unfold angleError
      rw [hcf, hsf, hss, hff, div_eq_iff (by positivity)]
      ring
    · unfold angleError
      rw [has, haa, hss, div_le_iff₀ (by positivity)]
      nlinarith [pow_pos he 4, pow_pos he 6]
    · unfold angleError
      rw [ham, haa, hmm, div_le_iff₀ (by positivity)]
      nlinarith [pow_pos he 4, pow_pos he 6]
  refine ⟨p1, ?_⟩
  intro δ hδ
  obtain ⟨e, he, h1, h2⟩ : ∃ e : ℝ, 0 < e ∧ e ≤ 1 / 2 ∧ e ≤ δ / 2 :=
    ⟨min 1 δ / 2, half_pos (lt_min one_pos hδ), by linarith [min_le_left 1 δ],
      by linarith [min_le_right 1 δ]⟩
  have hlt : e^2 < δ := by nlinarith
  obtain ⟨_, _, _, _, _, _, hsc, hsm, has, ham⟩ := p1 e he
  have haa : dot (a e) (a e) = 1 + e^2 := by
    show 1 * 1 + e * e + 0 * 0 = 1 + e^2
    ring
  refine ⟨e, he, ?_, hsc, ?_, by linarith, by linarith⟩
  · rw [haa, show 1 + e^2 - 1 = e^2 by ring, abs_of_nonneg (by positivity)]
    exact hlt
  · unfold angleError
    rw [hsm]
    simp
