import OMAStatements.S_mo_301839
import Mathlib

/-!
Along the punctured axis `(t, 0)` the relation reads `0 = b p * t`, so `b` vanishes there; by
continuity at the origin `b 0 = 0`. Along `(0, t)` the relation reads `a p * t = 0`, so `a 0 = 0`
in the same way. This contradicts the assumption that `a 0` and `b 0` are not both zero.
-/

theorem OMA.solution : type_of% @OMA.S_mo_301839.main := by
  rintro ⟨U, a, b, hU, h0, ha, hb, hne, h⟩
  have hU0 : U ∈ nhds (0 : ℂ × ℂ) := hU.mem_nhds h0
  have key : ∀ (c : ℂ × ℂ → ℂ) (e : ℂ × ℂ), ‖e‖ = 1 → ContinuousOn c U →
      (∀ t : ℝ, 0 < t → (t : ℂ) • e ∈ U → c ((t : ℂ) • e) = 0) → c 0 = 0 := by
    intro c e he hc hz
    by_contra hc0
    have h1 : ∀ᶠ p in nhds (0 : ℂ × ℂ), p ∈ U ∧ c p ≠ 0 :=
      (Filter.eventually_of_mem hU0 fun p hp => hp).and
        ((hc.continuousAt hU0).eventually_ne hc0)
    obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.mp h1
    have hp : dist (((ε / 2 : ℝ) : ℂ) • e) 0 < ε := by
      rw [dist_zero_right, norm_smul, he, mul_one, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (show (0 : ℝ) < ε / 2 by linarith)]
      linarith
    obtain ⟨hpU, hcp⟩ := hball hp
    exact hcp (hz (ε / 2) (by linarith) hpU)
  have e1 : ‖(((1 : ℂ), (0 : ℂ)) : ℂ × ℂ)‖ = 1 := by
    rw [Prod.norm_def]
    show max ‖(1 : ℂ)‖ ‖(0 : ℂ)‖ = 1
    rw [norm_one, norm_zero]
    exact max_eq_left zero_le_one
  have e2 : ‖(((0 : ℂ), (1 : ℂ)) : ℂ × ℂ)‖ = 1 := by
    rw [Prod.norm_def]
    show max ‖(0 : ℂ)‖ ‖(1 : ℂ)‖ = 1
    rw [norm_one, norm_zero]
    exact max_eq_right zero_le_one
  have hb0 : b 0 = 0 := by
    refine key b ((1 : ℂ), (0 : ℂ)) e1 hb fun t ht hpU => ?_
    have hpne : (t : ℂ) • (((1 : ℂ), (0 : ℂ)) : ℂ × ℂ) ≠ 0 := by
      intro h'
      have h'' : (t : ℂ) * 1 = 0 := congrArg Prod.fst h'
      rw [mul_one] at h''
      have h3 : t = 0 := by exact_mod_cast h''
      linarith
    have h2 : a ((t : ℂ) • (((1 : ℂ), (0 : ℂ)) : ℂ × ℂ)) * ((t : ℂ) * 0) =
        b ((t : ℂ) • (((1 : ℂ), (0 : ℂ)) : ℂ × ℂ)) * ((t : ℂ) * 1) := h _ hpU hpne
    rw [mul_zero, mul_zero, mul_one] at h2
    rcases mul_eq_zero.mp h2.symm with h3 | h3
    · exact h3
    · exfalso
      have h4 : t = 0 := by exact_mod_cast h3
      linarith
  have ha0 : a 0 = 0 := by
    refine key a ((0 : ℂ), (1 : ℂ)) e2 ha fun t ht hpU => ?_
    have hpne : (t : ℂ) • (((0 : ℂ), (1 : ℂ)) : ℂ × ℂ) ≠ 0 := by
      intro h'
      have h'' : (t : ℂ) * 1 = 0 := congrArg Prod.snd h'
      rw [mul_one] at h''
      have h3 : t = 0 := by exact_mod_cast h''
      linarith
    have h2 : a ((t : ℂ) • (((0 : ℂ), (1 : ℂ)) : ℂ × ℂ)) * ((t : ℂ) * 1) =
        b ((t : ℂ) • (((0 : ℂ), (1 : ℂ)) : ℂ × ℂ)) * ((t : ℂ) * 0) := h _ hpU hpne
    rw [mul_zero, mul_zero, mul_one] at h2
    rcases mul_eq_zero.mp h2 with h3 | h3
    · exact h3
    · exfalso
      have h4 : t = 0 := by exact_mod_cast h3
      linarith
  rcases hne with h1 | h1
  · exact h1 ha0
  · exact h1 hb0
