import OMAStatements.S_mo_265971
import Mathlib

/-!
(→) The blocks of splitGram give the block conditions, and R Rᵀ = 1 with
sqrt(μ² - 1)² = μ² - 1 gives the off-diagonal one. Each column w of W has
wᵀ A w = μ, and with v the i-th column of A⁻¹ (so A v = e_i), the inequality
0 ≤ (μ v - w_i w)ᵀ A (μ v - w_i w) = μ (μ (A⁻¹)ᵢᵢ - w_i²) bounds w_i.
(←) The Gram matrix is symmetric. If μ = 1 its off-diagonal block vanishes and
R = 1 works; otherwise R is the off-diagonal block divided by sqrt(μ² - 1).
-/

open Matrix in
theorem OMA.solution : type_of% @OMA.S_mo_265971.main := by
  intro n A μ hA hμ _ _
  have hsymm : Aᵀ = A := by
    have h := hA.isHermitian
    rwa [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] at h
  have hμ2 : 0 ≤ μ ^ 2 - 1 := by nlinarith
  constructor
  · rintro ⟨W, R, hdet, hR, hK⟩
    refine ⟨W, hdet, ?_, ?_⟩
    · intro i j
      have hdiag : (OMA.S_mo_265971.gram A W) j j =
          (fun k => (W k j : ℝ)) ⬝ᵥ (A *ᵥ fun k => (W k j : ℝ)) := by
        simp only [OMA.S_mo_265971.gram, Matrix.mul_apply, Matrix.transpose_apply,
          Matrix.map_apply, dotProduct, Matrix.mulVec, Finset.sum_mul, Finset.mul_sum]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => by ring
      obtain ⟨w, hw⟩ : ∃ w : OMA.S_mo_265971.Index n → ℝ, w = fun k => (W k j : ℝ) :=
        ⟨_, rfl⟩
      have hww : w ⬝ᵥ (A *ᵥ w) = μ := by
        rw [hw, ← hdiag, hK]
        rcases j with a | a <;> simp [OMA.S_mo_265971.splitGram]
      have hdetA : IsUnit A.det := (Matrix.isUnit_iff_isUnit_det A).mp hA.isUnit
      have hAv : A *ᵥ A⁻¹.col i = Pi.single i 1 := by
        rw [← Matrix.mulVec_single_one, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hdetA,
          Matrix.one_mulVec]
      have hsd : ∀ x y : OMA.S_mo_265971.Index n → ℝ, x ⬝ᵥ (A *ᵥ y) = y ⬝ᵥ (A *ᵥ x) := by
        intro x y
        rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hsymm, dotProduct_comm]
      have hwv : w ⬝ᵥ (A *ᵥ A⁻¹.col i) = (W i j : ℝ) := by
        rw [hAv, dotProduct_single, mul_one, hw]
      have hvv : A⁻¹.col i ⬝ᵥ (A *ᵥ A⁻¹.col i) = A⁻¹ i i := by
        rw [hAv, dotProduct_single, mul_one]
        rfl
      have hvw : A⁻¹.col i ⬝ᵥ (A *ᵥ w) = (W i j : ℝ) := by
        rw [hsd, hwv]
      have hx := hA.posSemidef.dotProduct_mulVec_nonneg (μ • A⁻¹.col i - (W i j : ℝ) • w)
      simp only [star_trivial, Matrix.mulVec_sub, Matrix.mulVec_smul, dotProduct_sub,
        sub_dotProduct, dotProduct_smul, smul_dotProduct, smul_eq_mul, hvv, hwv, hvw,
        hww] at hx
      exact Real.abs_le_sqrt (by nlinarith)
    · dsimp only
      rw [hK, OMA.S_mo_265971.splitGram, Matrix.toBlocks_fromBlocks₁₁,
        Matrix.toBlocks_fromBlocks₂₂, Matrix.toBlocks_fromBlocks₁₂]
      refine ⟨rfl, rfl, ?_⟩
      rw [Matrix.transpose_smul, Matrix.smul_mul, Matrix.mul_smul, hR, smul_smul,
        Real.mul_self_sqrt hμ2]
  · rintro ⟨W, hdet, -, hK⟩
    obtain ⟨h11, h22, h12⟩ := hK
    have hKs : (OMA.S_mo_265971.gram A W)ᵀ = OMA.S_mo_265971.gram A W := by
      simp only [OMA.S_mo_265971.gram, Matrix.transpose_mul, Matrix.transpose_transpose, hsymm,
        Matrix.mul_assoc]
    have h21 : (OMA.S_mo_265971.gram A W).toBlocks₂₁ =
        (OMA.S_mo_265971.gram A W).toBlocks₁₂ᵀ := by
      ext a b
      exact (congrFun (congrFun hKs (Sum.inr a)) (Sum.inl b)).symm
    by_cases hs : μ ^ 2 - 1 = 0
    · have h0 : (OMA.S_mo_265971.gram A W).toBlocks₁₂ = 0 :=
        Matrix.self_mul_conjTranspose_eq_zero.mp
          (by rw [Matrix.conjTranspose_eq_transpose_of_trivial, h12, hs, zero_smul])
      refine ⟨W, 1, hdet, by rw [Matrix.transpose_one, Matrix.mul_one], ?_⟩
      rw [← Matrix.fromBlocks_toBlocks (OMA.S_mo_265971.gram A W), h11, h22, h21, h0,
        OMA.S_mo_265971.splitGram, hs, Real.sqrt_zero, zero_smul, zero_smul,
        Matrix.transpose_zero]
    · obtain ⟨s, hsdef⟩ : ∃ s, s = Real.sqrt (μ ^ 2 - 1) := ⟨_, rfl⟩
      have hspos : 0 < s := by
        rw [hsdef]
        exact Real.sqrt_pos.mpr (lt_of_le_of_ne hμ2 (Ne.symm hs))
      have hss : s * s = μ ^ 2 - 1 := by
        rw [hsdef]
        exact Real.mul_self_sqrt hμ2
      have hsR : s • (s⁻¹ • (OMA.S_mo_265971.gram A W).toBlocks₁₂) =
          (OMA.S_mo_265971.gram A W).toBlocks₁₂ := by
        rw [smul_smul, mul_inv_cancel₀ hspos.ne', one_smul]
      refine ⟨W, s⁻¹ • (OMA.S_mo_265971.gram A W).toBlocks₁₂, hdet, ?_, ?_⟩
      · have hc : s⁻¹ * s⁻¹ * (μ ^ 2 - 1) = 1 := by
          rw [← hss, ← mul_inv, inv_mul_cancel₀ (mul_ne_zero hspos.ne' hspos.ne')]
        rw [Matrix.transpose_smul, Matrix.smul_mul, Matrix.mul_smul, h12, smul_smul, smul_smul,
          hc, one_smul]
      · rw [OMA.S_mo_265971.splitGram, ← hsdef, ← Matrix.transpose_smul, hsR]
        conv_lhs => rw [← Matrix.fromBlocks_toBlocks (OMA.S_mo_265971.gram A W)]
        rw [h11, h22, h21]
