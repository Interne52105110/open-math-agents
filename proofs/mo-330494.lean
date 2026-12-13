import OMAStatements.S_mo_330494
import Mathlib

/-!
Reindex the average by left translation. The projection commutes with the operator and carries eigenvectors to solutions of the same equation.
-/

open OMA.S_mo_330494 in
theorem OMA.solution : type_of% @OMA.S_mo_330494.main := by
  intro Γ _ _ V _ _ ρ D hd
  have inv (v : V) : groupAverage ρ v ∈ invariantSubspace ρ := by
    intro g
    simp only [groupAverage, LinearMap.smul_apply, LinearMap.sum_apply, map_smul, map_sum]
    congr 1
    exact (show (∑ x, ρ g (ρ x v)) = ∑ x, ρ x v by
      simpa only [Equiv.coe_mulLeft, map_mul, Module.End.mul_apply] using
        Equiv.sum_comp (Equiv.mulLeft g) (fun x => ρ x v))
  have fix (v : V) (hv : v ∈ invariantSubspace ρ) : groupAverage ρ v = v := by
    change ∀ g, ρ g v = v at hv
    have hc : (Fintype.card Γ : ℝ) ≠ 0 := by positivity
    simp only [groupAverage, LinearMap.smul_apply, LinearMap.sum_apply, hv,
      Finset.sum_const, Finset.card_univ]
    rw [← Nat.cast_smul_eq_nsmul ℝ, inv_smul_smul₀ hc]
  have comm (v : V) : D (groupAverage ρ v) = groupAverage ρ (D v) := by
    have h (g : Γ) : D (ρ g v) = ρ g (D v) := DFunLike.congr_fun (hd g) v
    simp only [groupAverage, LinearMap.smul_apply, LinearMap.sum_apply, map_smul, map_sum, h]
  refine ⟨inv, fix, comm, ?_, ?_⟩
  · intro l
    constructor
    · rintro ⟨v,hv,hn,he⟩
      exact ⟨v, he, by rw [fix v hv]; exact hn⟩
    · rintro ⟨v,he,hn⟩
      refine ⟨_, inv v, hn, ?_⟩
      rw [comm, ← map_smul, ← map_add, he, map_zero]
  · rintro h l ⟨v,_,hn,he⟩
    exact h l ⟨v,hn,he⟩
