import OMAStatements.S_mo_404184
import Mathlib

/-!
Expand the derivation rule twice. The mixed terms cancel, as do the triple composites in Jacobi.
-/

open OMA.S_mo_404184 in
theorem OMA.solution : type_of% @OMA.S_mo_404184.main := by
  intro k A _ _ _ m
  have rule (d : A →ₗ[k] A) :
      (∀ a b, gerstenhaber10 m d a b = 0) ↔
      (∀ a b, d (m a b) = m (d a) b + m a (d b)) := by
    exact ⟨fun h a b => (sub_eq_zero.mp (h a b)).symm,
      fun h a b => sub_eq_zero.mpr (h a b).symm⟩
  refine ⟨rule, ?_, ?_⟩
  · intro d e hd he a b
    have h := (rule d).mp hd
    have g := (rule e).mp he
    simp only [gerstenhaber10, commBracket, LinearMap.sub_apply, LinearMap.comp_apply,
      map_sub, h, g, map_add]
    abel
  · intro d e f
    ext x
    simp only [commBracket, LinearMap.add_apply, LinearMap.sub_apply, LinearMap.comp_apply,
      map_sub, LinearMap.zero_apply]
    abel
