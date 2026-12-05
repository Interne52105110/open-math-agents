import OMAStatements.S_mo_22597
import Mathlib

/-!
Take A = V = ℚ with the commutator bracket (which is zero), the action by multiplication and
d = 0, and omega = 1. The twisted differential at 0 is zero, so its kernel is all of ℚ, while
the twisted differential at 1 is minus the identity, whose kernel is trivial. A linear
equivalence between a nonzero space and the zero space cannot exist.
-/

theorem OMA.solution : type_of% @OMA.S_mo_22597.main := by
  let _ : LieRing ℚ := LieRing.ofAssociativeRing
  obtain ⟨g, hact, hd⟩ : ∃ g : OMA.S_mo_22597.TwoTermDGLA ℚ ℚ,
      g.act = LinearMap.mul ℚ ℚ ∧ g.d = 0 := by
    refine ⟨⟨LinearMap.mul ℚ ℚ, 0, ?_, ?_⟩, rfl, rfl⟩
    · intro a b x
      simp only [LinearMap.mul_apply']
      show (a * b - b * a) * x = a * (b * x) - b * (a * x)
      ring
    · intro a b
      simp
  refine ⟨ℚ, ℚ, inferInstance, inferInstance, inferInstance, inferInstance, g, 1, one_ne_zero,
    ?_, ?_⟩
  · intro h
    have := congrArg (fun T : ℚ →ₗ[ℚ] ℚ => T 1) h
    simp [OMA.S_mo_22597.twistedD, hact, hd] at this
  · refine ⟨fun e => ?_⟩
    have hk0 : ∀ v : ℚ, v ∈ LinearMap.ker (OMA.S_mo_22597.twistedD g 0) := by
      intro v
      simp [OMA.S_mo_22597.twistedD, hact, hd]
    have hk1 : ∀ v : ℚ, v ∈ LinearMap.ker (OMA.S_mo_22597.twistedD g 1) → v = 0 := by
      intro v hv
      simpa [OMA.S_mo_22597.twistedD, hact, hd] using hv
    have h1 : e ⟨1, hk0 1⟩ = 0 := Subtype.ext (hk1 _ (e ⟨1, hk0 1⟩).2)
    have h2 := congrArg Subtype.val ((LinearEquiv.map_eq_zero_iff e).mp h1)
    exact one_ne_zero h2
