import OMAStatements.S_mo_29958
import Mathlib

/-!
With `S = ker C`, the projection of `u` onto `S` equals `μ • v` iff `u - μ • v ∈ Sᗮ`, and in
finite dimension `Sᗮ = range C†` (`LinearMap.orthogonal_ker`). This gives the multiplier form
(replace `m` by `-m`). If `A v = μ • v` the difference is zero; if `A v ∈ S` its projection is itself.
-/

theorem OMA.solution : type_of% @OMA.S_mo_29958.main := by
  intro E F _ _ _ _ _ _ A C
  dsimp only
  intro v μ
  have hP : ∀ u : E, (C.ker.orthogonalProjectionOnto u = μ • v ↔ u - μ • (v : E) ∈ C.kerᗮ) := by
    intro u
    rw [Subtype.ext_iff, Submodule.coe_orthogonalProjectionOnto_apply, Submodule.coe_smul]
    constructor
    · intro h
      rw [← h]
      exact C.ker.sub_starProjection_mem_orthogonal u
    · intro h
      exact C.ker.eq_starProjection_of_mem_orthogonal (C.ker.smul_mem μ v.2) h
  refine ⟨?_, ?_, ?_⟩
  · rw [hP, LinearMap.orthogonal_ker, LinearMap.mem_range]
    constructor
    · rintro ⟨m, hm⟩
      refine ⟨-m, ?_⟩
      rw [map_neg, hm]
      abel
    · rintro ⟨m, hm⟩
      refine ⟨-m, ?_⟩
      rw [map_neg, ← hm]
      abel
  · intro h
    rw [hP, h, sub_self]
    exact Submodule.zero_mem _
  · intro hS h
    have e := C.ker.orthogonalProjectionOnto_mem_subspace_eq_self ⟨A v, hS⟩
    exact congrArg Subtype.val (e.symm.trans h)
