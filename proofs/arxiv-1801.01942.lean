import OMAStatements.S_arxiv_1801_01942
import Mathlib

/-!
Let N be the norm. Geometric sums give (X - 1) N = N (X - 1) = X ^ p - 1 = 0. Choosing u with
l u = 1 mod p gives (X ^ l) ^ u = X, so X ^ l - 1 and X - 1 are multiples of each other and have the
same kernel and range. On the fixed vectors of X, N is multiplication by p, so they are its range;
and if N v = 0 then p v is the sum of the v - X ^ r v, which all lie in the range of X - 1.
-/

theorem OMA.solution : type_of% @OMA.S_arxiv_1801_01942.main := by
  intro V _ _ _ p X l hp hXp hl
  have hN : OMA.S_arxiv_1801_01942.cyclicNorm p X = ∑ r ∈ Finset.range p, X ^ r := rfl
  have hp0 : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  have hXN : (X - 1) * OMA.S_arxiv_1801_01942.cyclicNorm p X = 0 := by
    rw [hN, mul_geom_sum, hXp, sub_self]
  have hNX : OMA.S_arxiv_1801_01942.cyclicNorm p X * (X - 1) = 0 := by
    rw [hN, geom_sum_mul, hXp, sub_self]
  obtain ⟨u, -, hu⟩ := Nat.exists_mul_mod_eq_one_of_coprime hl hp
  have hXlu : (X ^ l) ^ u = X := by
    rw [← pow_mul, ← Nat.div_add_mod (l * u) p, hu, pow_add, pow_mul, hXp, one_pow, one_mul,
      pow_one]
  have hX1 : X - 1 = (∑ i ∈ Finset.range u, (X ^ l) ^ i) * (X ^ l - 1) := by
    rw [geom_sum_mul, hXlu]
  have hX1' : X - 1 = (X ^ l - 1) * ∑ i ∈ Finset.range u, (X ^ l) ^ i := by
    rw [mul_geom_sum, hXlu]
  have kerEq : LinearMap.ker (X ^ l - 1) = LinearMap.ker (X - 1) := by
    apply le_antisymm
    · intro v hv
      rw [LinearMap.mem_ker] at hv ⊢
      rw [hX1, Module.End.mul_apply, hv, map_zero]
    · intro v hv
      rw [LinearMap.mem_ker] at hv ⊢
      rw [← geom_sum_mul, Module.End.mul_apply, hv, map_zero]
  have rangeEq : LinearMap.range (X ^ l - 1) = LinearMap.range (X - 1) := by
    apply le_antisymm
    · intro w hw
      obtain ⟨v, rfl⟩ := LinearMap.mem_range.1 hw
      exact LinearMap.mem_range.2
        ⟨(∑ i ∈ Finset.range l, X ^ i) v, by rw [← Module.End.mul_apply, mul_geom_sum]⟩
    · intro w hw
      obtain ⟨v, rfl⟩ := LinearMap.mem_range.1 hw
      exact LinearMap.mem_range.2
        ⟨(∑ i ∈ Finset.range u, (X ^ l) ^ i) v, by rw [← Module.End.mul_apply, ← hX1']⟩
  refine ⟨?_, ?_⟩
  · rw [kerEq]
    apply le_antisymm
    · intro w hw
      obtain ⟨v, rfl⟩ := LinearMap.mem_range.1 hw
      rw [LinearMap.mem_ker, ← Module.End.mul_apply, hXN, LinearMap.zero_apply]
    · intro v hv
      rw [LinearMap.mem_ker, LinearMap.sub_apply, Module.End.one_apply, sub_eq_zero] at hv
      have hpow : ∀ r : ℕ, (X ^ r) v = v := by
        intro r
        induction r with
        | zero => rw [pow_zero, Module.End.one_apply]
        | succ r ih => rw [pow_succ, Module.End.mul_apply, hv, ih]
      have hNv : OMA.S_arxiv_1801_01942.cyclicNorm p X v = (p : ℂ) • v := by
        rw [hN, LinearMap.sum_apply, Finset.sum_congr rfl (fun r _ => hpow r), Finset.sum_const,
          Finset.card_range, Nat.cast_smul_eq_nsmul]
      refine LinearMap.mem_range.2 ⟨(p : ℂ)⁻¹ • v, ?_⟩
      rw [map_smul, hNv, smul_smul, inv_mul_cancel₀ hp0, one_smul]
  · rw [rangeEq]
    apply le_antisymm
    · intro w hw
      obtain ⟨v, rfl⟩ := LinearMap.mem_range.1 hw
      rw [LinearMap.mem_ker, ← Module.End.mul_apply, hNX, LinearMap.zero_apply]
    · intro v hv
      rw [LinearMap.mem_ker] at hv
      have hmem : ∀ r : ℕ, v - (X ^ r) v ∈ LinearMap.range (X - 1) := fun r =>
        LinearMap.mem_range.2 ⟨-((∑ i ∈ Finset.range r, X ^ i) v), by
          rw [map_neg, ← Module.End.mul_apply, mul_geom_sum, LinearMap.sub_apply,
            Module.End.one_apply, neg_sub]⟩
      have hsum : ∑ r ∈ Finset.range p, (v - (X ^ r) v) = (p : ℂ) • v := by
        rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, ← LinearMap.sum_apply,
          ← hN, hv, sub_zero, Nat.cast_smul_eq_nsmul]
      have hin := Submodule.smul_mem _ (p : ℂ)⁻¹
        (hsum ▸ Submodule.sum_mem _ (fun r _ => hmem r))
      rw [smul_smul, inv_mul_cancel₀ hp0, one_smul] at hin
      exact hin
