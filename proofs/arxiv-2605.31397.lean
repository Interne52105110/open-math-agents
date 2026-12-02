import OMAStatements.S_arxiv_2605_31397
import Mathlib

/-!
Pointwise, the timed rotation by w of surface c d (a, b) equals surface c (-d) (-a, -(b + w)):
expand with the addition formulas for cosh and sinh and parity. Both inclusions follow, using
the parameters (-a, -b - w) for the reverse inclusion.
-/

theorem OMA.solution : type_of% @OMA.S_arxiv_2605_31397.main := by
  intro c d w
  have key : ∀ a b : ℝ, OMA.S_arxiv_2605_31397.timedRotation w
      (OMA.S_arxiv_2605_31397.surface c d (a, b)) =
      OMA.S_arxiv_2605_31397.surface c (-d) (-a, -(b + w)) := by
    intro a b
    have e1 : -a + -(b + w) = -((a + b) + w) := by ring
    simp only [OMA.S_arxiv_2605_31397.surface, OMA.S_arxiv_2605_31397.timedRotation, e1,
      Real.cosh_neg, Real.sinh_neg, Real.cosh_add, Real.sinh_add, Prod.mk.injEq]
    refine ⟨?_, ?_, ?_⟩ <;> ring
  ext p
  constructor
  · rintro ⟨_, ⟨⟨a, b⟩, rfl⟩, rfl⟩
    exact ⟨(-a, -(b + w)), (key a b).symm⟩
  · rintro ⟨⟨a, b⟩, rfl⟩
    have e2 : ((-(-a), -((-b - w) + w)) : ℝ × ℝ) = (a, b) :=
      Prod.ext (neg_neg a) (show -((-b - w) + w) = b by ring)
    refine ⟨OMA.S_arxiv_2605_31397.surface c d (-a, -b - w), ⟨_, rfl⟩, ?_⟩
    rw [key, e2]
