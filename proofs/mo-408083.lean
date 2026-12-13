import OMAStatements.S_mo_408083
import Mathlib

/-!
Invariance and symmetry give cyclic invariance. Apply skew symmetry
for the other permutations and evaluate Jacobi against the fourth vector.
-/

theorem OMA.solution : type_of% @OMA.S_mo_408083.main := by
  intro R L _ _ _ B hs hi C
  have cyc (x y z : L) : C x y z = C y z x := (hi x y z).trans (hs _ _)
  have sw (x y z : L) : C y x z = -C x y z := by
    change B ⁅y, x⁆ z = -B ⁅x, y⁆ z
    rw [← lie_skew y x, map_neg, LinearMap.neg_apply]
  refine ⟨?_, ?_, ?_⟩
  · intro x y z
    exact ⟨sw x y z, (cyc x z y).trans ((cyc z y x).trans (sw x y z)),
      (cyc z y x).trans (sw x y z), cyc x y z, (cyc z x y).symm⟩
  · intro x y
    have hz (a b : L) : C a a b = 0 := by simp [C]
    exact ⟨hz x y, (cyc x y y).trans (hz y x), (cyc x x y).symm.trans (hz x y)⟩
  · intro x y z w
    have hj : ⁅⁅x, y⁆, z⁆ + ⁅⁅y, z⁆, x⁆ + ⁅⁅z, x⁆, y⁆ = 0 := by
      rw [← lie_skew ⁅x, y⁆ z, ← lie_skew ⁅y, z⁆ x, ← lie_skew ⁅z, x⁆ y,
        ← neg_add, ← neg_add, lie_jacobi, neg_zero]
    have he := congrArg (fun t => B t w) hj
    simpa only [map_add, LinearMap.add_apply, map_zero, LinearMap.zero_apply] using he
