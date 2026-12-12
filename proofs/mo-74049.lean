import OMAStatements.S_mo_74049
import Mathlib

/-!
Reindexing the sum by `g ↦ h g` or `g ↦ g h` shows that `∑ g, g • v` is `H`-invariant and
unchanged when `v` is replaced by `h • v`. On an invariant vector `w` the average is
`|H|⁻¹ • |H| • w = w`. Idempotence and the description of the range follow.
-/

theorem OMA.solution : type_of% @OMA.S_mo_74049.main := by
  intro H k V _ _ _ _ _ _ _ hcard
  have hA : ∀ v : V, OMA.S_mo_74049.avgMap H k V v =
      (Fintype.card H : k)⁻¹ • ∑ g : H, g • v := fun v => rfl
  have hsum : ∀ (h : H) (v : V), h • ∑ g : H, g • v = ∑ g : H, g • v := by
    intro h v
    rw [Finset.smul_sum]
    simp_rw [smul_smul]
    exact Equiv.sum_comp (Equiv.mulLeft h) (fun g => g • v)
  have hsum2 : ∀ (h : H) (v : V), ∑ g : H, g • (h • v) = ∑ g : H, g • v := by
    intro h v
    simp_rw [smul_smul]
    exact Equiv.sum_comp (Equiv.mulRight h) (fun g => g • v)
  have hleft : ∀ (h : H) (v : V),
      h • OMA.S_mo_74049.avgMap H k V v = OMA.S_mo_74049.avgMap H k V v := by
    intro h v
    rw [hA, ← smul_comm ((Fintype.card H : k)⁻¹) h, hsum]
  have hfix : ∀ w : V, (∀ h : H, h • w = w) → OMA.S_mo_74049.avgMap H k V w = w := by
    intro w hw
    rw [hA]
    simp_rw [hw]
    rw [Finset.sum_const, Finset.card_univ, ← Nat.cast_smul_eq_nsmul k, smul_smul,
      inv_mul_cancel₀ hcard, one_smul]
  refine ⟨fun v => hfix _ (fun h => hleft h v), fun v => ?_, fun h v => ⟨hleft h v, ?_⟩⟩
  · rw [LinearMap.mem_range]
    constructor
    · rintro ⟨w, rfl⟩ h
      exact hleft h w
    · intro hv
      exact ⟨v, hfix v hv⟩
  · rw [hA, hA, hsum2]
