import OMAStatements.S_mo_447876
import Mathlib

/-!
Each symmetry is a reindexing of the sum over `ℤ^4` by an explicit bijection (`Equiv.tsum_eq`,
no summability needed) together with a pointwise identity of the summands. The summand is first
written as an explicit real expression in the real and imaginary parts of `z` and `τ`.
The `τ`-symmetries follow from the `z`-symmetries and the symmetry `z ↔ τ`.
-/

open OMA.S_mo_447876 in
theorem OMA.solution : type_of% @OMA.S_mo_447876.main := by
  have hS : ∀ (z τ : ℂ) (k : ℤ × ℤ × ℤ × ℤ), summand z τ k = Real.exp (-2 * Real.pi *
      (2 * ((((k.1 : ℝ) * τ.re + k.2.1) * z.re + ((k.2.2.1 : ℝ) * τ.re + k.2.2.2)) ^ 2 +
        ((k.1 : ℝ) * τ.im * z.re + (k.2.2.1 : ℝ) * τ.im) ^ 2 +
        (((k.1 : ℝ) * τ.re + k.2.1) ^ 2 + ((k.1 : ℝ) * τ.im) ^ 2) * z.im ^ 2) /
        (z.im * τ.im))) := by
    intro z τ k
    simp only [summand, Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.mul_re,
      Complex.mul_im, Complex.conj_re, Complex.conj_im, Complex.intCast_re, Complex.intCast_im]
    congr 1
    ring
  have hT : ∀ (f g : ℤ × ℤ × ℤ × ℤ → ℤ × ℤ × ℤ × ℤ), (∀ k, g (f k) = k) → (∀ k, f (g k) = k) →
      ∀ z τ z' τ' : ℂ, (∀ k, summand z τ k = summand z' τ' (f k)) →
        theta z τ = theta z' τ' := by
    intro f g hgf hfg z τ z' τ' h
    exact (tsum_congr h).trans (Equiv.tsum_eq ⟨f, g, hgf, hfg⟩ (summand z' τ'))
  have hSw : ∀ z τ : ℂ, theta z τ = theta τ z := by
    intro z τ
    refine hT (fun k => (k.1, k.2.2.1, k.2.1, k.2.2.2)) (fun k => (k.1, k.2.2.1, k.2.1, k.2.2.2))
      (fun _ => rfl) (fun _ => rfl) z τ τ z ?_
    intro k
    simp only [hS]
    congr 1
    ring
  have hConj : ∀ z τ : ℂ, theta (-(starRingEnd ℂ) z) τ = theta z τ := by
    intro z τ
    refine hT (fun k => (-k.1, -k.2.1, k.2.2.1, k.2.2.2)) (fun k => (-k.1, -k.2.1, k.2.2.1, k.2.2.2))
      (fun _ => by simp) (fun _ => by simp) _ τ z τ ?_
    intro k
    simp only [hS, Complex.neg_re, Complex.neg_im, Complex.conj_re, Complex.conj_im, neg_neg,
      Int.cast_neg]
    congr 1
    ring
  have hAdd : ∀ z τ : ℂ, theta (z + 1) τ = theta z τ := by
    intro z τ
    refine hT (fun k => (k.1, k.2.1, k.2.2.1 + k.1, k.2.2.2 + k.2.1))
      (fun k => (k.1, k.2.1, k.2.2.1 - k.1, k.2.2.2 - k.2.1))
      (fun _ => by simp) (fun _ => by simp) _ τ z τ ?_
    intro k
    simp only [hS, Complex.add_re, Complex.add_im, Complex.one_re, Complex.one_im, add_zero,
      Int.cast_add]
    congr 1
    ring
  have hInv : ∀ z τ : ℂ, 0 < z.im → 0 < τ.im → theta (-z⁻¹) τ = theta z τ := by
    intro z τ hz hτ
    refine hT (fun k => (k.2.2.1, k.2.2.2, -k.1, -k.2.1))
      (fun k => (-k.2.2.1, -k.2.2.2, k.1, k.2.1))
      (fun _ => by simp) (fun _ => by simp) _ τ z τ ?_
    intro k
    have h1 : z.re * z.re + z.im * z.im ≠ 0 :=
      (add_pos_of_nonneg_of_pos (mul_self_nonneg _) (mul_pos hz hz)).ne'
    have h2 : z.im ≠ 0 := hz.ne'
    have h3 : τ.im ≠ 0 := hτ.ne'
    simp only [hS, Complex.neg_re, Complex.neg_im, Complex.inv_re, Complex.inv_im,
      Complex.normSq_apply, Int.cast_neg]
    congr 1
    field_simp
    ring
  intro z τ hz hτ
  refine ⟨hSw z τ, hConj z τ, ?_, hAdd z τ, ?_, hInv z τ hz hτ, ?_⟩
  · exact (hSw _ _).trans ((hConj τ z).trans (hSw τ z))
  · exact (hSw _ _).trans ((hAdd τ z).trans (hSw τ z))
  · exact (hSw _ _).trans ((hInv τ z hτ hz).trans (hSw τ z))
