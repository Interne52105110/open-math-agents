import OMAStatements.S_mo_165197
import Mathlib

/-!
Both sets are invariant because isometries preserve the norm.
Restrict each isometry and its inverse to any invariant subset.
-/

theorem OMA.solution : type_of% @OMA.S_mo_165197.main := by
  intro G _ V _ _ ρ
  have hd (g : G) (v : V) : v ∈ Metric.closedBall (0 : V) 1 ↔
      ρ g v ∈ Metric.closedBall (0 : V) 1 := by simp [Metric.mem_closedBall]
  have hs (g : G) (v : V) : v ∈ Metric.sphere (0 : V) 1 ↔
      ρ g v ∈ Metric.sphere (0 : V) 1 := by simp
  have restrict (S : Set V) (h : ∀ g v, v ∈ S ↔ ρ g v ∈ S) :
      ∃ a : G → S ≃ₜ S, (∀ g (x : S), (a g x).1 = ρ g x.1) ∧
        (∀ x, a 1 x = x) ∧ ∀ g k x, a (g * k) x = a g (a k x) := by
    let a (g : G) : S ≃ₜ S :=
      { toFun := fun x => ⟨ρ g x.1, (h g _).mp x.2⟩
        invFun := fun x => ⟨(ρ g).symm x.1, (h g _).mpr (by simp)⟩
        left_inv := fun x => Subtype.ext ((ρ g).symm_apply_apply x.1)
        right_inv := fun x => Subtype.ext ((ρ g).apply_symm_apply x.1)
        continuous_toFun := ((ρ g).continuous.comp continuous_subtype_val).subtype_mk _
        continuous_invFun := ((ρ g).symm.continuous.comp continuous_subtype_val).subtype_mk _ }
    refine ⟨a, fun _ _ => rfl, ?_, ?_⟩
    · intro x
      apply Subtype.ext
      change ρ 1 x.1 = x.1
      rw [map_one]
      rfl
    · intro g k x
      apply Subtype.ext
      change ρ (g * k) x.1 = ρ g (ρ k x.1)
      rw [map_mul]
      rfl
  exact ⟨hd, hs, restrict _ hd, restrict _ hs⟩
