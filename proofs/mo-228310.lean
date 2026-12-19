import OMAStatements.S_mo_228310
import Mathlib

/-!
Pick a nonzero vector v i in the range of each projector. Orthogonality makes the family v
linearly independent, hence a basis since there are finrank of them. A map T commuting with
every P i satisfies T (v i) = P i (T (v i)), and applying P i to the expansion of T (v i) in the
basis kills every coordinate but the i-th.
-/

theorem OMA.solution : type_of% @OMA.S_mo_228310.main := by
  intro F V I _ _ _ _ _ P hcard hne hid horth
  have hx : ∀ i, ∃ x, P i x ≠ 0 := fun i => by
    by_contra h
    rw [not_exists] at h
    exact hne i (LinearMap.ext fun x => not_not.mp (h x))
  choose x hx using hx
  let v : I → V := fun i => P i (x i)
  have hv : ∀ i, P i (v i) = v i := fun i => hid i (x i)
  have hvo : ∀ i j, i ≠ j → P i (v j) = 0 := fun i j h => horth i j h (x j)
  have key : ∀ (g : I → F) i, P i (∑ j, g j • v j) = g i • v i := by
    intro g i
    rw [map_sum, Finset.sum_eq_single i]
    · rw [map_smul, hv]
    · intro j _ hj
      rw [map_smul, hvo i j (Ne.symm hj), smul_zero]
    · intro h
      exact absurd (Finset.mem_univ i) h
  have li : LinearIndependent F v := by
    rw [Fintype.linearIndependent_iff]
    intro g hg i
    have h := key g i
    rw [hg, map_zero] at h
    exact (smul_eq_zero.mp h.symm).resolve_right (hx i)
  let b := basisOfLinearIndependentOfCardEqFinrank' v li hcard
  have hb : ⇑b = v := coe_basisOfLinearIndependentOfCardEqFinrank' v li hcard
  refine ⟨b, fun T hT i => ?_⟩
  have hs := b.sum_repr (T (v i))
  rw [hb] at hs
  rw [hb]
  refine ⟨b.repr (T (v i)) i, ?_⟩
  calc T (v i) = T (P i (v i)) := by rw [hv]
    _ = P i (T (v i)) := (hT i (v i)).symm
    _ = P i (∑ j, b.repr (T (v i)) j • v j) := by rw [hs]
    _ = _ := key _ i
