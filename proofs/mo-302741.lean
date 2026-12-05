import OMAStatements.S_mo_302741
import Mathlib

/-!
Both directions are elementary rescalings by unit scalars. (→) |det U| = 1; pick c with
c^n = ζ / det U, so |c| = 1, and take W = c • U, phase = c^2. (←) Use the right side at ζ = 1 and
take U = μ • W with μ^2 = phase⁻¹.
-/

open Matrix in
theorem OMA.solution : type_of% @OMA.S_mo_302741.main := by
  intro n k hn hk A
  have hstar : ∀ c : ℂ, ‖c‖ = 1 → star c * c = 1 := by
    intro c hc
    calc star c * c = (‖c‖ : ℂ) ^ 2 := Complex.conj_mul' c
      _ = 1 := by rw [hc]; simp
  constructor
  · rintro ⟨U, d, hU, hd, hD⟩ ζ hζk
    have hζ : ‖ζ‖ = 1 :=
      (pow_eq_one_iff_of_nonneg (norm_nonneg ζ) (Nat.pos_iff_ne_zero.1 hk)).1 (by rw [← norm_pow, hζk, norm_one])
    have hdet : star U.det * U.det = 1 := by
      have h1 := congrArg det hU
      rw [det_mul, det_one, det_conjTranspose] at h1
      exact h1
    have h2 : (‖U.det‖ : ℂ) ^ 2 = 1 := (Complex.conj_mul' _).symm.trans hdet
    have h3 : ‖U.det‖ ^ 2 = 1 := by exact_mod_cast h2
    have hdU : ‖U.det‖ = 1 := (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 h3
    have hdU0 : U.det ≠ 0 := norm_ne_zero_iff.1 (by rw [hdU]; exact one_ne_zero)
    obtain ⟨c, hc⟩ := IsAlgClosed.exists_pow_nat_eq (ζ / U.det) hn
    have hcn : ‖c‖ = 1 :=
      (pow_eq_one_iff_of_nonneg (norm_nonneg c) (Nat.pos_iff_ne_zero.1 hn)).1
        (by rw [← norm_pow, hc, norm_div, hζ, hdU, div_one])
    have hcz : c ^ n * U.det = ζ := by rw [hc, div_mul_cancel₀ _ hdU0]
    have hc2 : (c ^ 2) ^ n = (c ^ n) ^ 2 := by rw [← pow_mul, ← pow_mul, mul_comm]
    refine ⟨c • U, d, c ^ 2, ?_, ?_, hd, ?_, ?_, ?_⟩
    · rw [conjTranspose_smul, smul_mul_assoc, mul_smul_comm, smul_smul, hU, hstar c hcn, one_smul]
    · rw [det_smul, Fintype.card_fin, hcz]
    · rw [norm_pow, hcn, one_pow]
    · rw [transpose_smul, smul_mul_assoc, smul_mul_assoc, mul_smul_comm, smul_smul, hD, sq]
    · rw [← hD, det_mul, det_mul, det_transpose, hc2]
      linear_combination (c ^ n * U.det + ζ) * A.det * hcz
  · intro h
    obtain ⟨W, d, phase, hW, -, hd, hph, hWA, -⟩ := h 1 (one_pow k)
    have phase0 : phase ≠ 0 := norm_ne_zero_iff.1 (by rw [hph]; exact one_ne_zero)
    obtain ⟨μ, hμ⟩ := IsAlgClosed.exists_pow_nat_eq phase⁻¹ (by norm_num : 0 < 2)
    have hμn : ‖μ‖ = 1 :=
      (pow_eq_one_iff_of_nonneg (norm_nonneg μ) two_ne_zero).1
        (by rw [← norm_pow, hμ, norm_inv, hph, inv_one])
    refine ⟨μ • W, d, ?_, hd, ?_⟩
    · rw [conjTranspose_smul, smul_mul_assoc, mul_smul_comm, smul_smul, hW, hstar μ hμn, one_smul]
    · rw [transpose_smul, smul_mul_assoc, smul_mul_assoc, mul_smul_comm, smul_smul, hWA, smul_smul,
        ← sq, hμ, inv_mul_cancel₀ phase0, one_smul]
