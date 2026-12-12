import OMAStatements.S_mo_23793
import Mathlib

/-!
The orbit is stable in both directions, as is its closure.
Conversely a nonempty invariant set contains an orbit. Apply minimality to closed fibers.
-/

open OMA.S_mo_23793 in
theorem OMA.solution : type_of% @OMA.S_mo_23793.main := by
  intro X _ D
  have step (x : X) : D '' orbit D x ⊆ orbit D x := by
    rintro _ ⟨_, ⟨n, rfl⟩, rfl⟩
    cases n with
    | ofNat n => exact ⟨Int.ofNat (n+1), Function.iterate_succ_apply' D n x⟩
    | negSucc n =>
      cases n with
      | zero => exact ⟨Int.ofNat 0, (D.apply_symm_apply x).symm⟩
      | succ n =>
        refine ⟨Int.negSucc n, ?_⟩
        simp only [iterZ, Function.iterate_succ_apply' D.symm (n+1), D.apply_symm_apply]
  have back (x : X) : orbit D x ⊆ D '' orbit D x := by
    rintro _ ⟨n, rfl⟩
    cases n with
    | negSucc n =>
      refine ⟨_, ⟨Int.negSucc (n+1), rfl⟩, ?_⟩
      simp only [iterZ, Function.iterate_succ_apply' D.symm (n+1), D.apply_symm_apply]
    | ofNat n =>
      cases n with
      | zero => exact ⟨_, ⟨Int.negSucc 0, rfl⟩, D.apply_symm_apply x⟩
      | succ n => exact ⟨_, ⟨Int.ofNat n, rfl⟩, (Function.iterate_succ_apply' D n x).symm⟩
  constructor
  · constructor
    · intro h x
      have he : D '' closure (orbit D x) = closure (orbit D x) := by
        rw [D.image_closure, Set.Subset.antisymm (step x) (back x)]
      have hx : x ∈ closure (orbit D x) := subset_closure ⟨Int.ofNat 0, rfl⟩
      rcases h _ isClosed_closure he with h0 | h1
      · rw [h0] at hx
        contradiction
      · exact dense_iff_closure_eq.mpr h1
    · intro h F hc he
      rcases F.eq_empty_or_nonempty with h0 | ⟨x, hx⟩
      · exact Or.inl h0
      right
      have hi : orbit D x ⊆ F := by
        rintro _ ⟨n, rfl⟩
        have hf : Set.MapsTo D F F := by
          intro y hy
          rw [← he]
          exact ⟨y, hy, rfl⟩
        have hb : Set.MapsTo D.symm F F := by
          intro y hy
          rw [← he] at hy
          obtain ⟨z, hz, rfl⟩ := hy
          rw [D.symm_apply_apply]
          exact hz
        cases n with
        | ofNat n => exact hf.iterate n hx
        | negSucc n => exact hb.iterate (n+1) hx
      exact Set.eq_univ_of_forall fun y => closure_minimal hi hc (h x y)
  · intro h Y _ _ f hc hf x y
    let F := {z | f z = f y}
    have he : D '' F = F := by
      ext z
      constructor
      · rintro ⟨w, hw, rfl⟩
        exact (hf w).trans hw
      · intro hz
        refine ⟨D.symm z, ?_, D.apply_symm_apply z⟩
        exact (hf _).symm.trans (by rw [D.apply_symm_apply]; exact hz)
    rcases h F (isClosed_eq hc continuous_const) he with h0 | h1
    · have hy : y ∈ F := rfl
      rw [h0] at hy
      contradiction
    · change x ∈ F
      rw [h1]
      exact Set.mem_univ x
