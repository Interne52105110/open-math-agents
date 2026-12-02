import OMAStatements.S_arxiv_2602_08153
import Mathlib

/-!
Write `χ` for the Euler characteristic. The vector is
`-(-χ • (1, 1) + (r + c₁ - χ) • (-2, 1) + (r + 2 c₁ - χ) • (1, -2))`, whose coordinates are
`-(-χ - 2 (r + c₁ - χ) + (r + 2 c₁ - χ)) = r` and
`-(-χ + (r + c₁ - χ) - 2 (r + 2 c₁ - χ)) = r + 3 c₁`: `χ` cancels.
-/

theorem OMA.solution : type_of% @OMA.S_arxiv_2602_08153.main := by
  intro r c₁ c₂
  have key : ∀ χ : ℤ, -((-χ) • ((1 : ℤ), (1 : ℤ)) + (r + c₁ - χ) • ((-2 : ℤ), (1 : ℤ)) +
      (r + 2 * c₁ - χ) • ((1 : ℤ), (-2 : ℤ))) = (r, r + 3 * c₁) := by
    intro χ
    show (-((-χ) * 1 + (r + c₁ - χ) * (-2) + (r + 2 * c₁ - χ) * 1),
      -((-χ) * 1 + (r + c₁ - χ) * 1 + (r + 2 * c₁ - χ) * (-2))) = _
    rw [Prod.mk.injEq]
    exact ⟨by ring, by ring⟩
  exact key (OMA.S_arxiv_2602_08153.eulerCharacteristic r c₁ c₂)
