import OMAStatements.S_arxiv_1811_06102
import Mathlib

/-!
Averaging kills the range of 1 - g (the sum of the powers of g is invariant under g, as g ^ N = 1),
so it factors through the coinvariants C. It also kills the torsion of C, because its values lie
in a rational vector space. The induced map on C modulo torsion is injective: if the average of x
vanishes then the sum of the g ^ i x vanishes, and in C this sum equals N times the class of x,
so that class is torsion. Corestricting to the range gives the required linear equivalence.
-/

open OMA.S_arxiv_1811_06102 in
theorem OMA.solution : type_of% @OMA.S_arxiv_1811_06102.main := by
  intro M V _ _ _ j g N hj hN hg C
  have hA : ∀ x, averaging j g N x = (N : ℚ)⁻¹ • j (∑ i ∈ Finset.range N, (g ^ i) x) := by
    intro x
    rw [← LinearMap.sum_apply]
    rfl
  have hS : ∀ x, ∑ i ∈ Finset.range N, (g ^ i) (g x) = ∑ i ∈ Finset.range N, (g ^ i) x := by
    intro x
    have h1 : ∀ i, (g ^ i) (g x) = (g ^ (i + 1)) x := by
      intro i
      rw [pow_succ, Module.End.mul_apply]
    simp only [h1]
    obtain ⟨k, rfl⟩ : ∃ k, N = k + 1 := ⟨N - 1, by omega⟩
    rw [Finset.sum_range_succ, Finset.sum_range_succ' (fun i => (g ^ i) x), hg, pow_zero]
  have h1 : LinearMap.range (1 - g) ≤ LinearMap.ker (averaging j g N) := by
    rintro _ ⟨y, rfl⟩
    rw [LinearMap.mem_ker, hA]
    simp only [LinearMap.sub_apply, Module.End.one_apply, map_sub, Finset.sum_sub_distrib, hS,
      sub_self, map_zero, smul_zero]
  let A1 := (LinearMap.range (1 - g)).liftQ (averaging j g N) h1
  have h2 : Submodule.torsion ℤ C ≤ LinearMap.ker A1 := by
    intro c hc
    obtain ⟨⟨k, hk⟩, hkc⟩ := (Submodule.mem_torsion_iff c).1 hc
    have hkc' : k • c = 0 := hkc
    have hk0 : (k : ℚ) ≠ 0 := Int.cast_ne_zero.2 (nonZeroDivisors.ne_zero hk)
    rw [LinearMap.mem_ker]
    have : (k : ℚ) • A1 c = 0 := by
      rw [Int.cast_smul_eq_zsmul ℚ, ← map_zsmul, hkc', map_zero]
    exact (smul_eq_zero.1 this).resolve_left hk0
  let A2 := (Submodule.torsion ℤ C).liftQ A1 h2
  have hA2 : ∀ x : M, A2 (Submodule.Quotient.mk (Submodule.Quotient.mk x)) =
      averaging j g N x := fun x => rfl
  have hmem : ∀ c, A2 c ∈ LinearMap.range (averaging j g N) := by
    intro c
    obtain ⟨c', rfl⟩ := Submodule.Quotient.mk_surjective _ c
    obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ c'
    exact ⟨x, (hA2 x).symm⟩
  have hgi : ∀ i y, (Submodule.Quotient.mk ((g ^ i) y) : C) = Submodule.Quotient.mk y := by
    intro i
    induction i with
    | zero =>
      intro y
      rw [pow_zero, Module.End.one_apply]
    | succ i ih =>
      intro y
      rw [pow_succ, Module.End.mul_apply, ih]
      have hy : y - g y ∈ LinearMap.range (1 - g) :=
        ⟨y, by rw [LinearMap.sub_apply, Module.End.one_apply]⟩
      exact ((Submodule.Quotient.eq (LinearMap.range (1 - g))).2 hy).symm
  have hinj : Function.Injective A2 := by
    refine (injective_iff_map_eq_zero A2).2 ?_
    intro c hc
    obtain ⟨c', rfl⟩ := Submodule.Quotient.mk_surjective _ c
    obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ c'
    rw [hA2, hA] at hc
    have hS0 : ∑ i ∈ Finset.range N, (g ^ i) x = 0 := by
      apply hj
      rw [map_zero]
      exact (smul_eq_zero.1 hc).resolve_left (inv_ne_zero (Nat.cast_ne_zero.2 hN.ne'))
    rw [Submodule.Quotient.mk_eq_zero, Submodule.mem_torsion_iff]
    refine ⟨⟨(N : ℤ), mem_nonZeroDivisors_of_ne_zero (by exact_mod_cast hN.ne')⟩, ?_⟩
    show (N : ℤ) • (Submodule.Quotient.mk x : C) = 0
    have : (Submodule.Quotient.mk (∑ i ∈ Finset.range N, (g ^ i) x) : C) = 0 := by
      rw [hS0, Submodule.Quotient.mk_zero]
    rw [← Submodule.mkQ_apply, map_sum] at this
    simp only [Submodule.mkQ_apply, hgi, Finset.sum_const, Finset.card_range] at this
    rw [natCast_zsmul]
    exact this
  refine ⟨LinearEquiv.ofBijective (LinearMap.codRestrict _ A2 hmem)
    ⟨fun a b hab => hinj (congrArg Subtype.val hab), ?_⟩, fun x => hA2 x⟩
  rintro ⟨_, ⟨x, rfl⟩⟩
  exact ⟨Submodule.Quotient.mk (Submodule.Quotient.mk x), Subtype.ext (hA2 x)⟩
