import OMAStatements.S_mo_448808
import Mathlib

/-!
With a flat transport (P y z ∘ P x y = P x z), evaluation at the base point b is an algebra
isomorphism from parallel endomorphisms onto End (F b); its inverse sends T to the family
x ↦ P b x ∘ T ∘ P x b. Two explicit nilpotent maps of the plane show that End (ℝ × ℝ) is
not commutative.
-/

theorem OMA.solution : type_of% @OMA.S_mo_448808.main := by
  refine ⟨fun M F _ _ P hP b => ?_, ?_⟩
  · have h1 : ∀ x (v : F x), P x x v = v := fun x v => (P x x).injective (hP x x x v)
    have h2 : ∀ x y (v : F x), P y x (P x y v) = v := fun x y v => by rw [hP, h1]
    refine ⟨{ toFun := fun s => s.val b
              invFun := fun T => ⟨fun x => (P b x).toLinearMap ∘ₗ T ∘ₗ (P x b).toLinearMap, by
                intro x y v
                show P x y (P b x (T (P x b v))) = P b y (T (P y b (P x y v)))
                rw [hP b x y, hP x y b]⟩
              left_inv := fun s => by
                have hs : ∀ x y v, P x y (s.val x v) = s.val y (P x y v) := s.property
                apply Subtype.ext
                funext x
                apply LinearMap.ext
                intro v
                show P b x (s.val b (P x b v)) = s.val x v
                rw [hs b x (P x b v), h2]
              right_inv := fun T => by
                apply LinearMap.ext
                intro v
                show P b b (T (P b b v)) = T v
                rw [h1, h1]
              map_mul' := fun _ _ => rfl
              map_add' := fun _ _ => rfl
              commutes' := fun _ => rfl }, fun _ => rfl⟩
  · refine ⟨(LinearMap.snd ℝ ℝ ℝ).prod 0, (0 : ℝ × ℝ →ₗ[ℝ] ℝ).prod (LinearMap.fst ℝ ℝ ℝ),
      fun h => ?_⟩
    have := congrArg (fun T : Module.End ℝ (ℝ × ℝ) => (T (1, 0)).1) h
    simp at this
