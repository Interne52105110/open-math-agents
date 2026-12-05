import OMAStatements.S_mo_466233
import Mathlib

/-!
X is compact Hausdorff, hence normal. The trace of W on X is closed in X; on it the map
x ↦ e x into ι → ℝ is continuous, and ι → ℝ has the Tietze extension property, so it extends
to g : C(X, ι → ℝ). Then P = e.symm ∘ g fixes the points of X lying in W.
-/

theorem OMA.solution : type_of% @OMA.S_mo_466233.main := by
  intro V ι _ _ _ _ _ _ W X hW hX e
  have : CompactSpace X := isCompact_iff_compactSpace.mp hX
  let s : Set X := {x | (x : V) ∈ W}
  have hs : IsClosed s := hW.preimage continuous_subtype_val
  let f : C(s, ι → ℝ) := ⟨fun x => e ⟨((x : X) : V), x.2⟩,
    e.continuous.comp ((continuous_subtype_val.comp continuous_subtype_val).subtype_mk _)⟩
  obtain ⟨g, hg⟩ := ContinuousMap.exists_restrict_eq hs f
  refine ⟨⟨fun x => e.symm (g x), e.symm.continuous.comp g.continuous⟩, fun x hx => ?_⟩
  have h1 : g x = f ⟨x, hx⟩ := by
    rw [← hg]
    rfl
  show e.symm (g x) = _
  rw [h1]
  exact e.symm_apply_apply _
