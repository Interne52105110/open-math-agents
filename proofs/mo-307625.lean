import OMAStatements.S_mo_307625
import Mathlib

/-!
The nonzero tensor factors carry scalar signs. Equal signs give the whole space and opposite signs have no nonzero fixed vector.
-/

open OMA.S_mo_307625 in
theorem OMA.solution : type_of% @OMA.S_mo_307625.main := by
  constructor
  · intro K E i j hi hn hj τ
    exact ⟨fun p => Prod.ext (hi _) (hj _), fun p h => hn _ (congrArg Prod.fst h)⟩
  · intro B _ _ _ E _ _ _ b₀ b₁ b₂ e₀ e₁ u v hu₀ hu₂ hv₀ hv₁ d
    have hz (q : Fin 2) : d 1 q = 0 := by
      apply Nat.eq_zero_of_le_zero
      exact (Submodule.finrank_le _).trans (by rw [Module.finrank_tensorProduct, b₁, zero_mul])
    have hn (p : Fin 3) (q : Fin 2)
        (h : TensorProduct.map (u p) (v q) = -LinearMap.id) : d p q = 0 := by
      unfold d
      rw [h]
      have hk : LinearMap.ker ((-LinearMap.id - LinearMap.id) :
          TensorProduct ℂ (B p) (E q) →ₗ[ℂ] TensorProduct ℂ (B p) (E q)) = ⊥ := by
        apply eq_bot_iff.mpr
        intro x hx
        change -x - x = 0 at hx
        have h2 : (2 : ℂ) • x = 0 := by
          rw [two_smul]
          exact neg_eq_zero.mp (by rw [neg_add, ← sub_eq_add_neg]; exact hx)
        exact (smul_eq_zero.mp h2).resolve_left (by norm_num)
      rw [hk]
      simp
    have hp (p : Fin 3) (q : Fin 2)
        (h : TensorProduct.map (u p) (v q) = LinearMap.id) :
        d p q = Module.finrank ℂ (B p) * Module.finrank ℂ (E q) := by
      unfold d
      rw [h, sub_self, LinearMap.ker_zero]
      simp [Module.finrank_tensorProduct]
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [hp 0 0 (by rw [hu₀, hv₀, TensorProduct.map_id]), b₀, e₀, one_mul]
    · rw [hz, hn 0 1 (by
        rw [hu₀, hv₁]
        apply TensorProduct.ext'
        intro a b
        simp [TensorProduct.tmul_neg]), zero_add]
    · rw [hz, hn 2 0 (by
        rw [hu₂, hv₀]
        apply TensorProduct.ext'
        intro a b
        simp [TensorProduct.neg_tmul]), zero_add]
    · rw [hp 2 1 (by
        rw [hu₂, hv₁]
        apply TensorProduct.ext'
        intro a b
        simp [TensorProduct.neg_tmul, TensorProduct.tmul_neg]), b₂, e₁, one_mul]
