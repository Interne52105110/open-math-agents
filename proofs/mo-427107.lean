import OMAStatements.S_mo_427107
import Mathlib

/-!
Every triangle boundary is a cycle (it vanishes off edges, is skew and has zero row sums), so the
triangle span lies in the cycle space. The quotient is a subsingleton iff the comap of the triangle
span to the cycles is everything, i.e. iff the cycles lie in the triangle span.
-/

theorem OMA.solution : type_of% @OMA.S_mo_427107.main := by
  intro V _ _ G
  have h1 : ∀ p q : V, G.Adj p q → ∀ i j : V, ¬ G.Adj i j →
      OMA.S_mo_427107.vertexDelta p i * OMA.S_mo_427107.vertexDelta q j = 0 := by
    intro p q hpq i j hij
    unfold OMA.S_mo_427107.vertexDelta
    by_cases hi : i = p
    · by_cases hj : j = q
      · subst hi hj
        exact absurd hpq hij
      · simp [hj]
    · simp [hi]
  have hs : ∀ p : V, ∑ j, OMA.S_mo_427107.vertexDelta p j = 1 := by
    intro p
    simp [OMA.S_mo_427107.vertexDelta]
  have hle : OMA.S_mo_427107.triangleSpan G ≤ OMA.S_mo_427107.cycles G := by
    apply Submodule.span_le.mpr
    rintro z ⟨a, b, c, hab, hbc, hca, rfl⟩
    change (_ ∧ _ ∧ _)
    refine ⟨fun i j hij => ?_, fun i j => ?_, fun i => ?_⟩
    · unfold OMA.S_mo_427107.triangleBoundary OMA.S_mo_427107.signedEdge
      linear_combination h1 a b hab i j hij - h1 b a hab.symm i j hij + h1 b c hbc i j hij
        - h1 c b hbc.symm i j hij + h1 c a hca i j hij - h1 a c hca.symm i j hij
    · unfold OMA.S_mo_427107.triangleBoundary OMA.S_mo_427107.signedEdge
      ring
    · unfold OMA.S_mo_427107.triangleBoundary OMA.S_mo_427107.signedEdge
      simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, hs]
      ring
  rw [OMA.S_mo_427107.cliqueH1, Submodule.Quotient.subsingleton_iff,
    Submodule.comap_subtype_eq_top]
  constructor
  · intro h
    exact h.ge
  · intro h
    exact le_antisymm hle h
