import OMAStatements.S_mo_272126
import Mathlib

/-!
Each generator is `b k + r (b k)`, which is fixed by the involution `r`. Conversely a fixed vector
`y` equals `(1/2) (y + r y)`, and expanding `y` in the basis writes `y + r y` as a combination of
the generators `b k + r (b k)`.
-/

theorem OMA.solution : type_of% @OMA.S_mo_272126.main := by
  intro E _ _ F V a b hb r hr hm h1 hF ha
  have hpow : ∀ (x : E) (n : ℕ), r (x ^ n) = r x ^ n := by
    intro x n
    induction n with
    | zero => rw [pow_zero, pow_zero, h1]
    | succ n ih => rw [pow_succ, hm, ih, pow_succ']
  have hgen : ∀ k : Fin 4 × Fin 4,
      F ^ k.1.val * a ^ k.2.val + (a ^ 4) ^ k.2.val * V ^ k.1.val = b k + r (b k) := by
    intro k
    rw [hb k, hm, hpow, hpow, hF, ha]
  apply le_antisymm
  · intro y hy
    rw [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.id_apply, sub_eq_zero] at hy
    have e : y + r y = ∑ k, b.repr y k • (b k + r (b k)) := by
      conv_lhs => rw [← b.sum_repr y]
      simp only [map_sum, map_smul, smul_add, Finset.sum_add_distrib]
    have hy2 : y + r y ∈ Submodule.span ℚ (Set.range (fun k : Fin 4 × Fin 4 =>
        F ^ k.1.val * a ^ k.2.val + (a ^ 4) ^ k.2.val * V ^ k.1.val)) := by
      rw [e]
      exact Submodule.sum_mem _ fun k _ =>
        Submodule.smul_mem _ _ (Submodule.subset_span ⟨k, hgen k⟩)
    have hy3 : y = (2 : ℚ)⁻¹ • (y + r y) := by
      rw [hy, ← two_smul ℚ y, smul_smul, inv_mul_cancel₀ (two_ne_zero : (2 : ℚ) ≠ 0), one_smul]
    rw [hy3]
    exact Submodule.smul_mem _ _ hy2
  · rw [Submodule.span_le]
    refine Set.range_subset_iff.2 fun k => ?_
    rw [SetLike.mem_coe, LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.id_apply, hgen k,
      map_add, hr (b k), add_comm, sub_self]
