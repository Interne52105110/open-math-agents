import OMAStatements.S_arxiv_2406_06733
import Mathlib

/-!
Since `J` is an isometry, the Cauchy-Schwarz inequality bounds the pairing by `‖a‖ * ‖H a‖`, so
the hypothesis gives `‖H a‖ ^ 2 < ‖a‖ * ‖H a‖` and hence `‖H a‖ < ‖a‖` for every nonzero `a`.
If `H ∘ H = -id`, take a nonzero `a`; then `H a` is nonzero and the bound applied to `H a` reads
`‖a‖ < ‖H a‖`, which contradicts the bound applied to `a`.
-/

theorem OMA.solution : type_of% @OMA.S_arxiv_2406_06733.main := by
  intro E _ _ _ J H hyp
  have h1 : ∀ a : E, a ≠ 0 → ‖H a‖ < ‖a‖ := by
    intro a ha
    have h := hyp a ha
    have hcs : inner ℝ a (-J (H a)) ≤ ‖a‖ * ‖H a‖ := by
      have h2 := real_inner_le_norm a (-J (H a))
      rwa [norm_neg, LinearIsometry.norm_map] at h2
    by_contra hge
    have hge' : ‖a‖ ≤ ‖H a‖ := not_lt.mp hge
    have h4 : ‖a‖ * ‖H a‖ ≤ ‖H a‖ * ‖H a‖ :=
      mul_le_mul_of_nonneg_right hge' (norm_nonneg _)
    nlinarith
  refine ⟨h1, ?_⟩
  intro heq
  obtain ⟨a, ha⟩ := exists_ne (0 : E)
  have e : H (H a) = -a := by
    have h2 := LinearMap.congr_fun heq a
    simpa using h2
  have hHa : H a ≠ 0 := by
    intro h0
    rw [h0, map_zero] at e
    exact ha (neg_eq_zero.mp e.symm)
  have h3 := h1 (H a) hHa
  rw [e, norm_neg] at h3
  exact lt_asymm h3 (h1 a ha)
