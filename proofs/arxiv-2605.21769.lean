import OMAStatements.S_arxiv_2605_21769
import Mathlib

/-!
Write gamma0 p = A p^2 - B p - 2. Multiplying by 1 + l > 0 gives A (1+l) = n (1+l) - 1 and
B (1+l) = (n+1)(1+l) - 3 l > 0. If n (1+l) ≤ 1 then A ≤ 0 < B and gamma0 p < 0 for p > 0.
Otherwise A > 0; with s = sqrt (B^2 + 8 A) > B the number q = (B + s)/(2 A) is a root and
gamma0 p = (p - q) (A p + A q - B) where A q - B = (s - B)/2 > 0, which gives everything.
-/

theorem OMA.solution : type_of% @OMA.S_arxiv_2605_21769.main := by
  intro n hn l hl1 hl0
  have hN : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hNpos : (0:ℝ) < n := by linarith
  have hd : 0 < 1 + l := by linarith
  obtain ⟨A, hAe⟩ : ∃ A : ℝ, A = (n:ℝ) - 1 + l / (1 + l) := ⟨_, rfl⟩
  obtain ⟨B, hBe⟩ : ∃ B : ℝ, B = (n:ℝ) + 1 - 3 * l / (1 + l) := ⟨_, rfl⟩
  have hg : ∀ p, OMA.S_arxiv_2605_21769.gamma0 n l p = A * p ^ 2 - B * p - 2 := by
    intro p
    rw [hAe, hBe, OMA.S_arxiv_2605_21769.gamma0]
  have hA : A * (1 + l) = (1 + l) * n - 1 := by
    rw [hAe, add_mul, div_mul_cancel₀ _ hd.ne']
    ring
  have hB : B * (1 + l) = ((n:ℝ) + 1) * (1 + l) - 3 * l := by
    rw [hBe, sub_mul, div_mul_cancel₀ _ hd.ne']
  have hBpos : 0 < B := by
    nlinarith [mul_pos (show (0:ℝ) < (n:ℝ) + 1 by linarith) hd]
  have h1 : OMA.S_arxiv_2605_21769.gamma0 n l 1 = -4 / (1 + l) := by
    rw [hg, eq_div_iff hd.ne']
    linear_combination hA - hB
  refine ⟨h1, ?_, ?_⟩
  · intro h p hp
    have h2 : 1 + l ≤ 1 / (n:ℝ) := by linarith
    rw [le_div_iff₀ hNpos] at h2
    have hAn : A ≤ 0 := by
      by_contra hc
      have := mul_pos (not_le.mp hc) hd
      linarith
    have h3 := mul_nonpos_of_nonpos_of_nonneg hAn (sq_nonneg p)
    have h4 := mul_pos hBpos (show (0:ℝ) < p by linarith)
    rw [hg]
    linarith
  · intro h
    have h2 : 1 / (n:ℝ) < 1 + l := by linarith
    rw [div_lt_iff₀ hNpos] at h2
    have hApos : 0 < A := by
      by_contra hc
      have := mul_nonpos_of_nonpos_of_nonneg (not_lt.mp hc) hd.le
      linarith
    obtain ⟨s, hse⟩ : ∃ s : ℝ, s = Real.sqrt (B ^ 2 + 8 * A) := ⟨_, rfl⟩
    have hs : s ^ 2 = B ^ 2 + 8 * A := by
      rw [hse, Real.sq_sqrt (by positivity)]
    have hs0 : 0 ≤ s := by
      rw [hse]
      exact Real.sqrt_nonneg _
    have hsB : B < s := by nlinarith
    obtain ⟨q, hqe⟩ : ∃ q : ℝ, q = (B + s) / (2 * A) := ⟨_, rfl⟩
    have hq0 : 0 < q := by
      rw [hqe]
      apply div_pos <;> linarith
    have hA0 : A ≠ 0 := hApos.ne'
    have hq : A * q = (B + s) / 2 := by
      rw [hqe]
      field_simp
    have hroot0 : A * (A * q ^ 2 - B * q - 2) = 0 := by
      linear_combination (A * q + (B + s) / 2 - B) * hq + (1 / 4) * hs
    have hroot : A * q ^ 2 - B * q - 2 = 0 :=
      (mul_eq_zero.mp hroot0).resolve_left hApos.ne'
    have hfac : ∀ p, OMA.S_arxiv_2605_21769.gamma0 n l p = (p - q) * (A * p + A * q - B) := by
      intro p
      rw [hg]
      linear_combination hroot
    have hpos : ∀ p : ℝ, 0 < p → 0 < A * p + A * q - B := by
      intro p hp
      have := mul_pos hApos hp
      linarith
    have hneg1 : OMA.S_arxiv_2605_21769.gamma0 n l 1 < 0 := by
      rw [h1]
      exact div_neg_of_neg_of_pos (by norm_num) hd
    refine ⟨q, ⟨hq0, ?_, ?_⟩, ?_, ?_⟩
    · rw [hfac]
      ring
    · intro r hr hr0
      rw [hfac] at hr0
      have := (mul_eq_zero.mp hr0).resolve_right (hpos r hr).ne'
      linarith
    · rw [hfac] at hneg1
      have := hpos 1 one_pos
      by_contra hc
      have := mul_nonneg (show (0:ℝ) ≤ 1 - q by linarith) this.le
      linarith
    · intro p hp hpq
      rw [hfac]
      exact mul_neg_of_neg_of_pos (by linarith) (hpos p (by linarith))
