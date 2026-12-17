import OMAStatements.S_mo_207544
import Mathlib

/-!
Compare the ranks over R, then use the dot product over A.
The two compatibility identities transport along the frame equivalence.
-/

open OMA.S_mo_207544 in
theorem OMA.solution : type_of% @OMA.S_mo_207544.main := by
  intro R A _ _ _ n _ e hn σ _
  refine ⟨?_, ⟨(dotProductEquiv A (Fin n)).toLinearMap,
    (dotProductEquiv A (Fin n)).bijective⟩, ?_⟩
  · rintro ⟨p, _, hp⟩
    have := Module.Free.of_equiv e.symm
    have := Module.Finite.equiv e.symm
    have ha : Module.finrank R A = 2 := by
      rw [e.finrank_eq, Module.finrank_pi, Fintype.card_fin]
    have h := (LinearEquiv.ofBijective p hp).finrank_eq
    rw [Module.finrank_linearMap, Module.finrank_pi_fintype, ha] at h
    simp at h
    omega
  · intro G p q
    refine ⟨⟨fun h v w => by rw [h]; rfl, fun h => ?_⟩, ?_⟩
    · exact LinearMap.ext fun v => LinearMap.ext fun w => h v w
    · constructor
      · intro hc
        constructor
        · intro a v w
          obtain ⟨x, rfl⟩ := G.toLin'.surjective v
          obtain ⟨y, rfl⟩ := G.toLin'.surjective w
          rw [← map_smul, ← map_smul]
          exact hc.1 a x y
        · intro v w
          obtain ⟨x, rfl⟩ := G.toLin'.surjective v
          obtain ⟨y, rfl⟩ := G.toLin'.surjective w
          exact hc.2 x y
      · intro hc
        constructor
        · intro a v w
          change p (G.toLin' (a • v)) (G.toLin' w) = p (G.toLin' v) (G.toLin' (σ a • w))
          rw [map_smul G.toLin', map_smul G.toLin', hc.1]
        · intro v w
          exact hc.2 _ _
