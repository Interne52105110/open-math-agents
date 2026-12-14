import OMAStatements.S_mo_235592
import Mathlib

/-!
Rationalization localizes at the nonzero integers. Take absolute values of annihilators, and test the diagonal action on constant vectors.
-/

open TensorProduct in
theorem OMA.solution : type_of% @OMA.S_mo_235592.main := by
  constructor
  · intro A _ x
    have e : x ⊗ₜ[ℤ] (1 : ℚ) = 0 ↔ (1 : ℚ) ⊗ₜ[ℤ] x = 0 := by
      rw [← (TensorProduct.comm ℤ A ℚ).map_eq_zero_iff, TensorProduct.comm_tmul]
    rw [e]
    change TensorProduct.mk ℤ ℚ A 1 x = 0 ↔ _
    rw [IsLocalizedModule.eq_zero_iff (nonZeroDivisors ℤ) (TensorProduct.mk ℤ ℚ A 1)]
    constructor
    · rintro ⟨s, hs⟩
      change (s : ℤ) • x = 0 at hs
      have hn := mem_nonZeroDivisors_iff_ne_zero.mp s.property
      refine ⟨s.val.natAbs, Int.natAbs_pos.mpr hn, ?_⟩
      rw [← natCast_zsmul, Int.natCast_natAbs]
      rcases le_total 0 s.val with h | h
      · rwa [abs_of_nonneg h]
      · rw [abs_of_nonpos h, neg_smul, hs, neg_zero]
    · rintro ⟨k, hk, h⟩
      refine ⟨⟨k, mem_nonZeroDivisors_iff_ne_zero.mpr (by positivity)⟩, ?_⟩
      change (k : ℤ) • x = 0
      simpa using h
  · intro K G V _ _ _ _ k hk ρ
    constructor
    · intro h g
      apply LinearEquiv.ext
      intro v
      exact congrFun (LinearEquiv.congr_fun (h g) (fun _ => v)) ⟨0, hk⟩
    · intro h g
      apply LinearEquiv.ext
      intro v
      funext i
      exact LinearEquiv.congr_fun (h g) (v i)