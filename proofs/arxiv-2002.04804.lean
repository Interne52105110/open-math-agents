import OMAStatements.S_arxiv_2002_04804
import Mathlib

/-!
Both quantities `V₁ ^ 2 + V₂ ^ 2` and `Ψ (N * X) + V₂` have derivative zero at every point of
`[a, b]` (the two contributions cancel), so each of them is constant on `[a, b]`.
-/

theorem OMA.solution : type_of% @OMA.S_arxiv_2002_04804.main := by
  intro a b N X V₁ V₂ Ψ hΨ hX hV₁ hV₂
  have hE : ∀ s ∈ Set.Icc a b, HasDerivAt (fun r => V₁ r * V₁ r + V₂ r * V₂ r) 0 s := by
    intro s hs
    have h : HasDerivAt (fun r => V₁ r * V₁ r + V₂ r * V₂ r) _ s :=
      ((hV₁ s hs).mul (hV₁ s hs)).add ((hV₂ s hs).mul (hV₂ s hs))
    convert h using 1
    ring
  have hP : ∀ s ∈ Set.Icc a b, HasDerivAt (fun r => Ψ (N * X r) + V₂ r) 0 s := by
    intro s hs
    have h1 : HasDerivAt (fun r => N * X r) _ s := (hX s hs).const_mul N
    have h2 : HasDerivAt Ψ (deriv Ψ (N * X s)) (N * X s) := (hΨ s hs).hasDerivAt
    have h : HasDerivAt (fun r => Ψ (N * X r) + V₂ r) _ s := (h2.comp s h1).add (hV₂ s hs)
    convert h using 1
    ring
  have const : ∀ g : ℝ → ℝ, (∀ s ∈ Set.Icc a b, HasDerivAt g 0 s) →
      ∀ s ∈ Set.Icc a b, g s = g a := by
    intro g hg
    exact constant_of_has_deriv_right_zero
      (fun x hx => (hg x hx).continuousAt.continuousWithinAt)
      (fun x hx => (hg x ⟨hx.1, hx.2.le⟩).hasDerivWithinAt)
  intro s hs t ht
  have e1 : V₁ s * V₁ s + V₂ s * V₂ s = V₁ a * V₁ a + V₂ a * V₂ a := const _ hE s hs
  have e2 : V₁ t * V₁ t + V₂ t * V₂ t = V₁ a * V₁ a + V₂ a * V₂ a := const _ hE t ht
  have p1 : Ψ (N * X s) + V₂ s = Ψ (N * X a) + V₂ a := const _ hP s hs
  have p2 : Ψ (N * X t) + V₂ t = Ψ (N * X a) + V₂ a := const _ hP t ht
  constructor
  · rw [sq, sq, sq, sq]
    linarith
  · linarith
