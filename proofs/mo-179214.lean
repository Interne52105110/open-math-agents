import OMAStatements.S_mo_179214
import Mathlib

/-!
Part 1: each half of `separates` is the contrapositive of `SeparatingLeft`/`SeparatingRight`.
Part 2: the weak topology on `WeakBilin B` is induced by `x ↦ (y ↦ B x y)` into the
Hausdorff space `F → K`. If this map is injective the space is T2; conversely, if `B x = 0`
then `x` and `0` are inseparable, hence equal in a T2 space. Apply this to `B` and `B.flip`.
-/

theorem OMA.solution : type_of% @OMA.S_mo_179214.main := by
  intro K E F _ _ _ _ _ B
  dsimp only
  refine ⟨?_, ?_⟩
  · constructor
    · rintro ⟨h1, h2⟩
      refine ⟨fun x hx => ?_, fun y hy => ?_⟩
      · by_contra hne
        obtain ⟨y, hy⟩ := h1 x hne
        exact hy (hx y)
      · by_contra hne
        obtain ⟨x, hx⟩ := h2 y hne
        exact hx (hy x)
    · rintro ⟨h1, h2⟩
      refine ⟨fun x hx => ?_, fun y hy => ?_⟩
      · by_contra hne
        exact hx (h1 x fun y => by_contra fun h => hne ⟨y, h⟩)
      · by_contra hne
        exact hy (h2 y fun x => by_contra fun h => hne ⟨x, h⟩)
  · intro _ _
    have claim : ∀ (E' F' : Type) [AddCommGroup E'] [Module K E'] [AddCommGroup F']
        [Module K F'] (B' : E' →ₗ[K] F' →ₗ[K] K),
        T2Space (WeakBilin B') ↔ ∀ x : E', x ≠ 0 → ∃ y, B' x y ≠ 0 := by
      intro E' F' _ _ _ _ B'
      have hind : Topology.IsInducing (fun (x : WeakBilin B') y => B' x y) := ⟨rfl⟩
      constructor
      · intro _ x hx
        by_contra hne
        have h0 : ∀ y, B' x y = 0 := fun y => by_contra fun h => hne ⟨y, h⟩
        have heq : (fun y => B' x y) = (fun y => B' (0 : E') y) := by
          funext y
          rw [h0 y, map_zero, LinearMap.zero_apply]
        have hins : @Inseparable (WeakBilin B') _ x 0 :=
          hind.inseparable_iff.mp (Inseparable.of_eq heq)
        exact hx hins.eq
      · intro h
        refine T2Space.of_injective_continuous
          (f := fun (x : WeakBilin B') y => B' x y) ?_ (WeakBilin.coeFn_continuous B')
        intro (a : E') (b : E') hab
        by_contra hne
        obtain ⟨y, hy⟩ := h (a - b) (sub_ne_zero.mpr hne)
        apply hy
        have hy' : B' a y = B' b y := congrFun hab y
        rw [map_sub, LinearMap.sub_apply, hy', sub_self]
    rw [claim E F B, claim F E B.flip]
    simp only [LinearMap.flip_apply]
