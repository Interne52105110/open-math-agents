import OMAStatements.S_mo_292386
import Mathlib

/-!
For an involution x ≠ 1 write A = ρ x, so A * A = 1. Applying the hypothesis to x and 1 gives
A + 1 = c • B with B invertible. If c ≠ 0 then A + 1 is invertible and (A + 1) * (A - 1) = 0
forces A = 1, so x = 1 by injectivity. Hence c = 0 and A = -1. Two nonidentity involutions
therefore have the same image -1, so they are equal by injectivity.
-/

theorem OMA.solution : type_of% @OMA.S_mo_292386.main := by
  intro K V G _ _ _ _ ρ hinj hadd g h hg hh hgg hhh
  have key : ∀ x : G, x ≠ 1 → x * x = 1 → (ρ x : Module.End K V) = -1 := by
    intro x hx hxx
    have hA : (ρ x : Module.End K V) * ρ x = 1 := by
      rw [← Units.val_mul, ← map_mul, hxx, map_one, Units.val_one]
    obtain ⟨c, k, hck⟩ := hadd x 1
    rw [map_one, Units.val_one] at hck
    by_cases hc : c = 0
    · rw [hc, zero_smul] at hck
      exact eq_neg_of_add_eq_zero_left hck
    · exfalso
      apply hx
      apply hinj
      rw [map_one]
      apply Units.ext
      rw [Units.val_one]
      have hprod : ((ρ x : Module.End K V) + 1) * ((ρ x : Module.End K V) - 1) = 0 := by
        rw [add_mul, mul_sub, mul_sub, hA]
        simp only [one_mul, mul_one]
        abel
      rw [hck] at hprod
      have hinv : (c⁻¹ • (((ρ k)⁻¹ : (Module.End K V)ˣ) : Module.End K V)) *
          (c • (ρ k : Module.End K V)) = 1 := by
        rw [smul_mul_smul_comm, inv_mul_cancel₀ hc, one_smul, Units.inv_mul]
      have h3 : (ρ x : Module.End K V) - 1 = 0 := by
        calc (ρ x : Module.End K V) - 1
            = (c⁻¹ • (((ρ k)⁻¹ : (Module.End K V)ˣ) : Module.End K V)) *
              (c • (ρ k : Module.End K V)) * ((ρ x : Module.End K V) - 1) := by
              rw [hinv, one_mul]
          _ = 0 := by rw [mul_assoc, hprod, mul_zero]
      exact sub_eq_zero.mp h3
  apply hinj
  apply Units.ext
  rw [key g hg hgg, key h hh hhh]
