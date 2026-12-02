import OMAStatements.S_arxiv_2606_25641
import Mathlib

/-!
(a) If v i is a unit, a ↦ a • v is injective, so R ≃ span {v}, and the kernel of the i-th
coordinate is a complement: w = (w i * (v i)⁻¹) • v + (the rest). (b) Take v = e 1; it spans P.
If no coordinate of v were a unit, all would lie in the maximal ideal, and the functional
e⁻¹ ∘ (projection onto P along Q), which sends v to 1, would send v into the maximal ideal by
linearity. (c) Comparing w = a • v and v = b • w at a unit coordinate gives a * b = 1, and
uniqueness of the unit follows by evaluating at a unit coordinate of v.
-/

theorem OMA.solution : type_of% @OMA.S_arxiv_2606_25641.main := by
  intro R _ _ n
  refine ⟨?_, ?_, ?_⟩
  · rintro v ⟨i, hi⟩
    refine ⟨⟨(LinearEquiv.ofInjective (LinearMap.toSpanSingleton R _ v) ?_).trans
      (LinearEquiv.ofEq _ _ (LinearMap.range_toSpanSingleton v))⟩,
      LinearMap.ker (LinearMap.proj i), ?_⟩
    · refine (injective_iff_map_eq_zero _).2 fun a ha => ?_
      have h2 : a * v i = 0 := by simpa using congrFun ha i
      exact (hi.mul_left_eq_zero).1 h2
    · constructor
      · rw [Submodule.disjoint_def]
        intro x hx hx0
        obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.1 hx
        have h2 : a * v i = 0 := by simpa using hx0
        rw [hi.mul_left_eq_zero.1 h2, zero_smul]
      · rw [Submodule.codisjoint_iff_exists_add_eq]
        intro z
        refine ⟨(z i * ↑hi.unit⁻¹) • v, z - (z i * ↑hi.unit⁻¹) • v,
          Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self v), ?_, add_sub_cancel _ _⟩
        rw [LinearMap.mem_ker, LinearMap.proj_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
          mul_assoc, hi.val_inv_mul, mul_one, sub_self]
  · rintro P ⟨⟨e⟩, Q, hPQ⟩
    have hspan : Submodule.span R {(e 1 : Fin n → R)} = P := by
      apply le_antisymm
      · rw [Submodule.span_le, Set.singleton_subset_iff]
        exact (e 1).2
      · intro x hx
        rw [Submodule.mem_span_singleton]
        refine ⟨e.symm ⟨x, hx⟩, ?_⟩
        have := congrArg Subtype.val (e.map_smul (e.symm ⟨x, hx⟩) 1)
        rw [smul_eq_mul, mul_one, e.apply_symm_apply] at this
        exact this.symm
    refine ⟨_, ?_, hspan⟩
    by_contra hne
    have hm : ∀ j, (e 1 : Fin n → R) j ∈ IsLocalRing.maximalIdeal R := fun j =>
      (IsLocalRing.mem_maximalIdeal _).2 (mem_nonunits_iff.2 fun hu => hne ⟨j, hu⟩)
    have h1 : (e.symm.toLinearMap ∘ₗ P.projectionOnto Q hPQ) (e 1 : Fin n → R) = 1 := by
      show e.symm (P.projectionOnto Q hPQ (e 1 : Fin n → R)) = 1
      rw [Submodule.projectionOnto_apply_left, e.symm_apply_apply]
    have hmem : (e.symm.toLinearMap ∘ₗ P.projectionOnto Q hPQ) (e 1 : Fin n → R) ∈
        IsLocalRing.maximalIdeal R := by
      rw [LinearMap.pi_apply_eq_sum_univ]
      exact Ideal.sum_mem _ fun j _ => by
        rw [smul_eq_mul]
        exact Ideal.mul_mem_right _ _ (hm j)
    rw [h1] at hmem
    exact mem_nonunits_iff.1 ((IsLocalRing.mem_maximalIdeal _).1 hmem) isUnit_one
  · intro v w hv hw
    obtain ⟨i, hi⟩ := hv
    obtain ⟨k, hk⟩ := hw
    constructor
    · intro h
      have hw' : w ∈ Submodule.span R {v} := by
        rw [h]
        exact Submodule.mem_span_singleton_self w
      have hv' : v ∈ Submodule.span R {w} := by
        rw [← h]
        exact Submodule.mem_span_singleton_self v
      obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.1 hw'
      obtain ⟨b, hb⟩ := Submodule.mem_span_singleton.1 hv'
      have h3 := congrFun (show (a * b) • w = w by rw [mul_smul, hb, ha]) k
      rw [Pi.smul_apply, smul_eq_mul] at h3
      have hab : a * b = 1 := hk.mul_right_cancel (h3.trans (one_mul _).symm)
      have hau : IsUnit a := IsUnit.of_mul_eq_one b hab
      refine ⟨hau.unit, show (hau.unit : R) • v = w by rw [hau.unit_spec, ha], ?_⟩
      intro u hu
      apply Units.ext
      rw [hau.unit_spec]
      have h4 := congrFun (hu.trans ha.symm) i
      rw [Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul] at h4
      exact hi.mul_right_cancel h4
    · rintro ⟨u, hu, -⟩
      rw [← hu, Submodule.span_singleton_smul_eq u.isUnit]
