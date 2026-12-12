import OMAStatements.S_mo_461746
import Mathlib

/-!
Separate a traceless matrix into its skew-Hermitian and Hermitian parts.
Taking adjoints recovers the two summands uniquely. Expand the bracket bilinearly.
-/

open OMA.S_mo_461746 Matrix in
theorem OMA.solution : type_of% @OMA.S_mo_461746.main := by
  intro n
  have hI : star Complex.I = -Complex.I := Complex.conj_I
  have hs (p : su n × su n) :
      (complexify n p).valᴴ = -p.1.val + Complex.I • p.2.val := by
    simp [complexify, hI, p.1.property.1, p.2.property.1]
  refine ⟨?_, ⟨?_, ?_⟩, ?_⟩
  · intro A B
    constructor
    · simp [lieBracket, A.property.1, B.property.1]
    · rw [lieBracket, trace_sub, trace_mul_comm, sub_self]
  · intro p q he
    have h := congrArg Subtype.val he
    have hh := congrArg Matrix.conjTranspose h
    rw [hs, hs] at hh
    change p.1.val + Complex.I • p.2.val = q.1.val + Complex.I • q.2.val at h
    apply Prod.ext <;> apply Subtype.ext <;> ext i j
    all_goals
      have ha := congrArg (fun M : Matrix (Fin n) (Fin n) ℂ => M i j) h
      have hb := congrArg (fun M : Matrix (Fin n) (Fin n) ℂ => M i j) hh
      simp only [Matrix.add_apply, Matrix.neg_apply, Matrix.smul_apply, smul_eq_mul] at ha hb
    · linear_combination ha / 2 - hb / 2
    · apply mul_left_cancel₀ Complex.I_ne_zero
      linear_combination ha / 2 + hb / 2
  · rintro ⟨M, hm⟩
    let A := (2 : ℂ)⁻¹ • (M - Mᴴ)
    let B := (-(2 : ℂ)⁻¹ * Complex.I) • (M + Mᴴ)
    have ha : Aᴴ = -A := by
      unfold A
      rw [conjTranspose_smul, conjTranspose_sub, conjTranspose_conjTranspose, ← smul_neg, neg_sub]
      simp
    have hb : Bᴴ = -B := by
      unfold B
      rw [conjTranspose_smul, conjTranspose_add, conjTranspose_conjTranspose, add_comm Mᴴ M,
        ← neg_smul]
      simp [hI]
    refine ⟨(⟨A, ha, by simp [A, trace_sub, trace_smul, trace_conjTranspose, hm]⟩, ⟨B, hb, by simp [B, trace_add, trace_smul, trace_conjTranspose, hm]⟩), ?_⟩
    apply Subtype.ext
    change A + Complex.I • B = M
    rw [show Complex.I • B = (2 : ℂ)⁻¹ • (M + Mᴴ) by
      unfold B
      rw [smul_smul]
      congr 1
      linear_combination -(2 : ℂ)⁻¹ * Complex.I_sq]
    ext i j
    simp [A]
    ring
  · intro p q
    change lieBracket (p.1.val + Complex.I • p.2.val) (q.1.val + Complex.I • q.2.val) = _
    have hi (M : Matrix (Fin n) (Fin n) ℂ) : Complex.I • Complex.I • M = -M := by
      rw [smul_smul, Complex.I_mul_I, neg_one_smul]
    simp only [lieBracket, add_mul, mul_add, smul_mul_assoc, mul_smul_comm, hi, smul_add, smul_sub]
    abel
