import OMAStatements.S_mo_471304
import Mathlib

/-!
The scalar diagonal sum cancels the first pair of terms.
The remaining defect is the negative sum of squared norms of traceless parts.
Commuting with the elementary matrices characterizes scalar matrices.
-/

open Matrix OMA.S_mo_471304 in
open scoped ComplexOrder in
theorem OMA.solution : type_of% @OMA.S_mo_471304.main := by
  intro r n hr R hR lam hsum
  have hp : (0 : ℂ) < r := by exact_mod_cast hr
  have hn := hp.ne'
  let D := fun A : Matrix (Fin r) (Fin r) ℂ => A - (A.trace / (r : ℂ)) • 1
  have ht (A : Matrix (Fin r) (Fin r) ℂ) : (D A).trace = 0 := by
    simp [D, trace_smul, div_mul_cancel₀ _ hn]
  have hid (A B : Matrix (Fin r) (Fin r) ℂ) :
      (r : ℂ) * (A * B).trace - A.trace * B.trace = r * (D A * D B).trace := by
    change _ = _ * (D A * (B - _)).trace
    rw [mul_sub, trace_sub, Matrix.mul_smul, mul_one, trace_smul, ht, smul_zero, sub_zero]
    unfold D
    rw [sub_mul, trace_sub, Matrix.smul_mul, one_mul, trace_smul, smul_eq_mul,
      mul_sub, ← mul_assoc, mul_div_cancel₀ _ hn]
  let T := fun i j => (D (R i j) * (D (R i j))ᴴ).trace
  have htpos (i j) : 0 ≤ T i j :=
    (posSemidef_self_mul_conjTranspose _).trace_nonneg
  have hd (i j) : D (R j i) = (D (R i j))ᴴ := by
    rw [hR i j]
    simp [D, conjTranspose_smul]
  have he : lubkeIntegrand R = -((r : ℂ) * ∑ i, ∑ j, T i j) := by
    unfold lubkeIntegrand
    have hz : (r : ℂ) * (∑ i, ∑ j, (R i i * R j j).trace) -
        (∑ i, ∑ j, (R i i).trace * (R j j).trace) = 0 := by
      simp only [← trace_sum, ← Finset.mul_sum, ← Finset.sum_mul]
      rw [hid, hsum]
      have hD : D ((lam : ℂ) • 1) = 0 := by
        simp [D, trace_smul, mul_div_cancel_right₀ _ hn]
      rw [hD, zero_mul, trace_zero, mul_zero]
    rw [hz, zero_sub]
    congr 1
    simp only [Finset.mul_sum, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    rw [hid, hd i j]
  refine ⟨?_, ?_, ?_⟩
  · have h0 : 0 ≤ (r : ℂ) * ∑ i, ∑ j, T i j :=
      mul_nonneg hp.le (Finset.sum_nonneg fun i _ =>
        Finset.sum_nonneg fun j _ => htpos i j)
    have h := Complex.nonneg_iff.mp h0
    rw [he, Complex.neg_im, Complex.neg_re, ← h.2, neg_zero]
    exact ⟨rfl, neg_nonpos.mpr h.1⟩
  · rw [he, neg_eq_zero, mul_eq_zero, or_iff_right hn,
      Finset.sum_eq_zero_iff_of_nonneg (fun i _ => Finset.sum_nonneg fun j _ => htpos i j)]
    simp only [Finset.mem_univ, forall_const]
    apply forall_congr'
    intro i
    rw [Finset.sum_eq_zero_iff_of_nonneg (fun j _ => htpos i j)]
    simp only [Finset.mem_univ, forall_const, T,
      trace_mul_conjTranspose_self_eq_zero_iff, D, sub_eq_zero]
  · constructor
    · intro h i j X
      conv_lhs => rw [h i j]
      rw [Matrix.smul_mul, Matrix.mul_smul, one_mul, mul_one, sub_self]
    · intro h i j
      obtain ⟨c, hc⟩ := mem_range_scalar_of_commute_single (M := R i j)
        (fun a b _ => (sub_eq_zero.mp (h i j (Matrix.single a b 1))).symm)
      rw [← hc, scalar_apply, ← smul_one_eq_diagonal]
      simp [trace_smul, mul_div_cancel_right₀ _ hn]
