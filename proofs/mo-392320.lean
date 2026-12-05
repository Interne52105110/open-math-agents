import OMAStatements.S_mo_392320
import Mathlib

/-!
Let K = Q[X]/(g), a cubic field. A cubic over a field is reducible iff it has a root, so the
left side says f has a root x in K. If f is reducible over Q it has a rational root, which stays a
root in K; if AdjoinRoot f is isomorphic to K, the image of root f is a root in K. Conversely, if f
is irreducible and has a root x in K, the lift AdjoinRoot f -> K sending root f to x is an
injective map between 3-dimensional Q-spaces, hence an isomorphism.
-/

open Polynomial in
theorem OMA.solution : type_of% @OMA.S_mo_392320.main := by
  intro f g hf hg hgi
  have : Fact (Irreducible g) := ⟨hgi⟩
  have hf0 : f ≠ 0 := by
    intro h
    rw [h, natDegree_zero] at hf
    norm_num at hf
  have hg0 : g ≠ 0 := by
    intro h
    rw [h, natDegree_zero] at hg
    norm_num at hg
  have hP : (f.map (algebraMap ℚ (AdjoinRoot g))).natDegree = 3 := by
    rw [natDegree_map]
    exact hf
  have hP0 : f.map (algebraMap ℚ (AdjoinRoot g)) ≠ 0 := by
    intro h
    rw [h, natDegree_zero] at hP
    norm_num at hP
  have key : ¬ Irreducible (f.map (algebraMap ℚ (AdjoinRoot g))) ↔
      ∃ x, (f.map (algebraMap ℚ (AdjoinRoot g))).IsRoot x := by
    rw [irreducible_iff_roots_eq_zero_of_degree_le_three (by omega) (by omega)]
    constructor
    · intro h
      obtain ⟨x, hx⟩ := Multiset.exists_mem_of_ne_zero h
      exact ⟨x, (mem_roots'.1 hx).2⟩
    · rintro ⟨x, hx⟩ h
      have hm : x ∈ (f.map (algebraMap ℚ (AdjoinRoot g))).roots := mem_roots'.2 ⟨hP0, hx⟩
      rw [h] at hm
      exact Multiset.notMem_zero x hm
  refine key.trans ?_
  constructor
  · rintro ⟨x, hx⟩
    by_cases hfi : Irreducible f
    · right
      have : Fact (Irreducible f) := ⟨hfi⟩
      have hx' : aeval x f = 0 := by
        rw [← eval_map_algebraMap]
        exact hx
      let φ := AdjoinRoot.liftAlgHom f (Algebra.ofId ℚ (AdjoinRoot g)) x hx'
      have hinj : Function.Injective φ := φ.toRingHom.injective
      have : Module.Finite ℚ (AdjoinRoot f) := (AdjoinRoot.powerBasis hf0).finite
      have : Module.Finite ℚ (AdjoinRoot g) := (AdjoinRoot.powerBasis hg0).finite
      have H : Module.finrank ℚ (AdjoinRoot f) = Module.finrank ℚ (AdjoinRoot g) := by
        rw [(AdjoinRoot.powerBasis hf0).finrank, (AdjoinRoot.powerBasis hg0).finrank,
          AdjoinRoot.powerBasis_dim, AdjoinRoot.powerBasis_dim, hf, hg]
      have hsurj : Function.Surjective φ :=
        (LinearMap.injective_iff_surjective_of_finrank_eq_finrank H (f := φ.toLinearMap)).1 hinj
      exact ⟨AlgEquiv.ofBijective φ ⟨hinj, hsurj⟩⟩
    · left
      exact hfi
  · rintro (h | he)
    · rw [irreducible_iff_roots_eq_zero_of_degree_le_three (by omega) (by omega)] at h
      obtain ⟨r, hr⟩ := Multiset.exists_mem_of_ne_zero h
      exact ⟨_, (mem_roots'.1 hr).2.map⟩
    · obtain ⟨e⟩ := he
      refine ⟨e (AdjoinRoot.root f), ?_⟩
      rw [IsRoot.def, eval_map_algebraMap]
      have h1 := aeval_algHom_apply e (AdjoinRoot.root f) f
      rw [AdjoinRoot.aeval_eq, AdjoinRoot.mk_self, map_zero] at h1
      exact h1
