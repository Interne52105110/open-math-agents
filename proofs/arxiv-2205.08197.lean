import OMAStatements.S_arxiv_2205_08197
import Mathlib

/-!
With `X = 10 v - 5 e₅ - 2 e₆` and `Y = -390 u + 300 v + shift`, the polynomial identity
`3 X² - Y² = 390 * linking u v - 364` holds as soon as the four signs square to one. Hence the
linking equation is the same as the Pell equation, the substitution is inverted by the two exact
divisions, and the pair `(u, v)` is determined by `(X, Y)`, which gives uniqueness.
-/

theorem OMA.solution : type_of% @OMA.S_arxiv_2205_08197.main := by
  intro n ξ₁ ξ₂ e₃ e₄ e₅ e₆ X Y h3 h4 h5 h6 _ _
  have key : ∀ u v : ℤ,
      3 * (10 * v - 5 * e₅ - 2 * e₆) ^ 2 -
        (-390 * u + 300 * v + OMA.S_arxiv_2205_08197.shift e₃ e₄ e₅ e₆) ^ 2 =
      390 * OMA.S_arxiv_2205_08197.linking u v e₃ e₄ e₅ e₆ - 364 := by
    intro u v
    unfold OMA.S_arxiv_2205_08197.shift OMA.S_arxiv_2205_08197.linking
    linear_combination (-130 : ℤ) * h3 + 39 * h4 - 195 * h5 - 78 * h6
  constructor
  · rintro ⟨⟨u, v⟩, ⟨hch, hlink, hX, hY⟩, -⟩
    have hch' : OMA.S_arxiv_2205_08197.chamber ξ₁ ξ₂ u v := hch
    have hlink' : OMA.S_arxiv_2205_08197.linking u v e₃ e₄ e₅ e₆ = 1 - 4 * n := hlink
    have hX' : X = 10 * v - 5 * e₅ - 2 * e₆ := hX
    have hY' : Y = -390 * u + 300 * v + OMA.S_arxiv_2205_08197.shift e₃ e₄ e₅ e₆ := hY
    have hv : (X + 5 * e₅ + 2 * e₆) / 10 = v := by
      rw [hX', show 10 * v - 5 * e₅ - 2 * e₆ + 5 * e₅ + 2 * e₆ = 10 * v by ring]
      exact Int.mul_ediv_cancel_left v (by norm_num)
    have hnum : 300 * v + OMA.S_arxiv_2205_08197.shift e₃ e₄ e₅ e₆ - Y = 390 * u := by
      rw [hY']
      ring
    have hu : 390 * u / 390 = u := Int.mul_ediv_cancel_left u (by norm_num)
    show 3 * X ^ 2 - Y ^ 2 = 26 - 1560 * n ∧ 10 ∣ X + 5 * e₅ + 2 * e₆ ∧
      390 ∣ 300 * ((X + 5 * e₅ + 2 * e₆) / 10) +
        OMA.S_arxiv_2205_08197.shift e₃ e₄ e₅ e₆ - Y ∧
      OMA.S_arxiv_2205_08197.chamber ξ₁ ξ₂
        ((300 * ((X + 5 * e₅ + 2 * e₆) / 10) +
          OMA.S_arxiv_2205_08197.shift e₃ e₄ e₅ e₆ - Y) / 390)
        ((X + 5 * e₅ + 2 * e₆) / 10)
    rw [hv, hnum, hu]
    refine ⟨?_, ?_, Dvd.intro u rfl, hch'⟩
    · have hk := key u v
      rw [← hX', ← hY', hlink'] at hk
      linarith
    · exact ⟨v, by rw [hX']; ring⟩
  · intro h
    have h' : 3 * X ^ 2 - Y ^ 2 = 26 - 1560 * n ∧ 10 ∣ X + 5 * e₅ + 2 * e₆ ∧
      390 ∣ 300 * ((X + 5 * e₅ + 2 * e₆) / 10) +
        OMA.S_arxiv_2205_08197.shift e₃ e₄ e₅ e₆ - Y ∧
      OMA.S_arxiv_2205_08197.chamber ξ₁ ξ₂
        ((300 * ((X + 5 * e₅ + 2 * e₆) / 10) +
          OMA.S_arxiv_2205_08197.shift e₃ e₄ e₅ e₆ - Y) / 390)
        ((X + 5 * e₅ + 2 * e₆) / 10) := h
    obtain ⟨hpell, ⟨v, hv⟩, hdiv, hch⟩ := h'
    have hv' : (X + 5 * e₅ + 2 * e₆) / 10 = v := by
      rw [hv]
      exact Int.mul_ediv_cancel_left v (by norm_num)
    rw [hv'] at hdiv hch
    obtain ⟨u, hu⟩ := hdiv
    have hu' : (300 * v + OMA.S_arxiv_2205_08197.shift e₃ e₄ e₅ e₆ - Y) / 390 = u := by
      rw [hu]
      exact Int.mul_ediv_cancel_left u (by norm_num)
    rw [hu'] at hch
    have hX : X = 10 * v - 5 * e₅ - 2 * e₆ := by linarith
    have hY : Y = -390 * u + 300 * v + OMA.S_arxiv_2205_08197.shift e₃ e₄ e₅ e₆ := by linarith
    have hlink : OMA.S_arxiv_2205_08197.linking u v e₃ e₄ e₅ e₆ = 1 - 4 * n := by
      have hk := key u v
      rw [← hX, ← hY, hpell] at hk
      linarith
    refine ⟨(u, v), ⟨hch, hlink, hX, hY⟩, ?_⟩
    rintro ⟨u', v'⟩ ⟨-, -, hX2, hY2⟩
    have hX2' : X = 10 * v' - 5 * e₅ - 2 * e₆ := hX2
    have hY2' : Y = -390 * u' + 300 * v' + OMA.S_arxiv_2205_08197.shift e₃ e₄ e₅ e₆ := hY2
    have hvv : v' = v := by linarith
    have huu : u' = u := by linarith
    rw [huu, hvv]
