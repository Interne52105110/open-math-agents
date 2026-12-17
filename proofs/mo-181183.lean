import OMAStatements.S_mo_181183
import Mathlib

/-!
The middle Hodge line contains no nonzero real pair. Thus the gamma
filtration drops entirely at p. Compute the two jumps and use parity.
-/

open OMA.S_mo_181183 in
theorem OMA.solution : type_of% @OMA.S_mo_181183.main := by
  intro p q hp hq he
  have pq : p < q := by omega
  have odd : Odd (q - p) := ⟨q, by omega⟩
  have real : Complex.I ^ (q - p + 1) = (-1 : ℂ) ^ p := by
    rw [show q - p + 1 = 2 * (-p) by omega, zpow_mul, zpow_neg]
    simp [Complex.I_sq, neg_one_zpow_eq_ite]
    split <;> simp
  refine ⟨real, ?_, ?_⟩
  · unfold deligneComplex deligneComplexLine
    rw [max_eq_right pq.le, min_eq_left pq.le, max_eq_left pq.le, min_eq_right pq.le,
      ← mul_zpow, Complex.I_mul_I, odd.neg_one_zpow]
  have gp : gammaFil p q p = ⊤ := by simp [gammaFil, hodgeFil]
  have gz (k : ℤ) (hk : p < k) : gammaFil p q k = ⊥ := by
    apply eq_bot_iff.mpr
    rintro ⟨x, y⟩ h
    change ((x : ℂ), (y : ℂ)) ∈ hodgeFil p q k at h
    have hh : ((x : ℂ), (y : ℂ)) ∈ ℂ ∙ ((1 : ℂ), Complex.I) := by
      unfold hodgeFil at h
      rw [if_neg (by omega)] at h
      split at h
      · exact h
      · exact (show (⊥ : Submodule ℂ (ℂ × ℂ)) ≤ ℂ ∙ ((1 : ℂ), Complex.I) from bot_le) h
    obtain ⟨z, hz⟩ := Submodule.mem_span_singleton.mp hh
    have h1 := congrArg Prod.fst hz
    have h2 := congrArg Prod.snd hz
    simp at h1 h2
    rw [h1] at h2
    have hx := congrArg Complex.im h2
    have hy := congrArg Complex.re h2
    simp at hx hy
    simp [hx, hy.symm]
  have hl : Module.finrank ℂ (ℂ ∙ ((1 : ℂ), Complex.I)) = 1 :=
    finrank_span_singleton (by simp)
  have fl (b : Bool) : Module.finrank ℝ (frobeniusLine b) = 1 := by
    unfold frobeniusLine
    apply finrank_span_singleton
    cases b <;> simp
  have h0 : hodgeFil p q p = ⊤ := by simp [hodgeFil]
  have h1 : hodgeFil p q (p+1) = ℂ ∙ ((1 : ℂ), Complex.I) := by
    rw [hodgeFil, if_neg (by omega), if_pos (by omega)]
  have h2 : hodgeFil p q q = ℂ ∙ ((1 : ℂ), Complex.I) := by
    rw [hodgeFil, if_neg (by omega), if_pos le_rfl]
  have h3 : hodgeFil p q (q+1) = ⊥ := by
    rw [hodgeFil, if_neg (by omega), if_neg (by omega)]
  have fp : filtrationTerm p q p = -p := by
    rw [filtrationTerm, hodgeGrade, gammaGrade, gp, gz (p+1) (by omega), h0, h1, hl]
    simp [Module.finrank_prod]
  have fq : filtrationTerm p q q = q := by
    rw [filtrationTerm, hodgeGrade, gammaGrade, gz q pq, gz (q+1) (by omega), h2, h3, hl]
    simp
  have sp (b) : signedGammaGrade p q p b = 1 := by
    rw [signedGammaGrade, gp, gz (p+1) (by omega), top_inf_eq, bot_inf_eq, fl]
    simp
  have sqg (b) : signedGammaGrade p q q b = 0 := by
    rw [signedGammaGrade, gz q pq, gz (q+1) (by omega), sub_self]
  unfold fontainePerrinRiouReal fontainePerrinRiouComplex
  rw [Finset.sum_pair pq.ne, Finset.sum_pair pq.ne, fp, fq, sp, sp, sqg, sqg]
  constructor
  · refine Eq.trans (congrArg (fun e : ℤ => Complex.I ^ e) ?_) real
    ring
  · rw [show -p + q = q - p by omega, odd.neg_one_zpow]
