import OMAStatements.S_arxiv_2512_02570
import Mathlib

/-!
The parity hypothesis gives `u` with `(m₁ + m₂) - (n₁ + n₂) = 2 * u`. Take `u₁ = u` and
`u₂ = m₁ - n₁ + u`; both coordinates are then checked by linear arithmetic.
-/

theorem OMA.solution : type_of% @OMA.S_arxiv_2512_02570.main := by
  intro m₁ m₂ n₁ n₂ h
  obtain ⟨u, hu⟩ : ∃ u : ℤ, (m₁ + m₂) - (n₁ + n₂) = 2 * u :=
    ⟨((m₁ + m₂) - (n₁ + n₂)) / 2, by omega⟩
  refine ⟨u, m₁ - n₁ + u, ?_⟩
  refine Prod.ext ?_ ?_
  · show m₁ = n₁ + u * (-1) + (m₁ - n₁ + u) * 1
    ring
  · show m₂ = n₂ + u * 3 + (m₁ - n₁ + u) * (-1)
    linarith
