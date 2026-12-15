import OMAStatements.S_mo_61568
import Mathlib

/-!
The units of the complex field act irreducibly on the complex line.
The unit two acts by its kth power on tensors, ruling out the invariant functional.
-/

open OMA.S_mo_61568 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_61568.main) := by
  intro H
  let ρ : Representation ℂ ℂˣ ℂ :=
    { toFun := fun g => (g : ℂ) • LinearMap.id
      map_one' := by simp; rfl
      map_mul' := by intro a b; ext; simp [mul_comm] }
  have hi : ρ.IsIrreducible := by
    refine { exists_pair_ne := ⟨⊥, ⊤, fun h => ?_⟩
             eq_bot_or_eq_top := fun S => ?_ }
    · exact bot_ne_top (α := Submodule ℂ ℂ) (congrArg Subrepresentation.toSubmodule h)
    · exact (eq_bot_or_eq_top S.toSubmodule).imp
        (fun h => Subrepresentation.toSubmodule_injective h)
        (fun h => Subrepresentation.toSubmodule_injective h)
  obtain ⟨k, hk, v, f, hv, _, hf⟩ := H ℂˣ ℂ ρ hi
  let g : ℂˣ := Units.mk0 2 (by norm_num)
  have he : tensorPowerAction ρ k g = (2 : ℂ) ^ k • LinearMap.id := by
    apply PiTensorProduct.ext
    apply MultilinearMap.ext
    intro x
    simp only [tensorPowerAction, LinearMap.compMultilinearMap_apply,
      PiTensorProduct.map_tprod, LinearMap.smul_apply, LinearMap.id_apply]
    have h := (PiTensorProduct.tprod ℂ).map_smul_univ (fun _ : Fin k => (2 : ℂ)) x
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin] at h
    exact h
  have h := hf g v
  rw [he, LinearMap.smul_apply, LinearMap.id_apply, map_smul, hv, smul_eq_mul, mul_one] at h
  have hn : (2 : ℕ) ^ k = 1 := by exact_mod_cast h
  exact (one_lt_pow₀ (by decide : 1 < (2 : ℕ)) (by omega : k ≠ 0)).ne' hn
