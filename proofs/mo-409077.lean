import OMAStatements.S_mo_409077
import Mathlib

/-!
On the one-point type the full relation is not contained in the empty one. Copying after `r`
implies copying before `r` by substituting the equality. Discarding after `r` is total exactly
when every `x` is related to something. The two ways of copying agree exactly when `r` is
single-valued: apply the equality of relations to the pair `(y, z)`.
-/

theorem OMA.solution : type_of% @OMA.S_mo_409077.main := by
  refine ⟨⟨fun _ _ => True, fun _ _ => False,
    fun h => h PUnit.unit PUnit.unit trivial⟩, ?_⟩
  intro X Y r
  refine ⟨?_, ?_, ?_⟩
  · rintro x y ⟨h1, h2⟩
    exact ⟨h1, h2 ▸ h1⟩
  · constructor
    · intro h x
      have h1 := congrFun (congrFun h x) PUnit.unit
      exact Eq.mpr h1 trivial
    · intro h
      funext x u
      exact propext ⟨fun _ => trivial, fun _ => h x⟩
  · constructor
    · intro h x y z hy hz
      have h1 : OMA.S_mo_409077.afterCopy r x (y, z) := ⟨hy, hz⟩
      rw [← h] at h1
      exact h1.2
    · intro h
      funext x p
      apply propext
      constructor
      · rintro ⟨h1, h2⟩
        exact ⟨h1, h2 ▸ h1⟩
      · rintro ⟨h1, h2⟩
        exact ⟨h1, h x p.1 p.2 h1 h2⟩
