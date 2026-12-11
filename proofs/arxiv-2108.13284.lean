import OMAStatements.S_arxiv_2108_13284
import Mathlib

/-!
The minimum `M n` is rewritten with sums over `Finset.range (n / 4)` and sign sequences indexed
by `ℕ`. For the recursion, from an optimal sign sequence `σ` for `n = 2^s` we build
`σ' j = σ (j / 4) * τ (j % 4)` with `τ = (-1, 1, 1, -1)`; the identity
`-sin(A-3x) + sin(A-x) + sin(A+x) - sin(A+3x) = 4 sin x sin 2x sin A` shows that the signed sum
of `σ'` for `4n` is `4 sin(π/(4n)) sin(π/(2n))` times that of `σ` for `n`. The product bound follows
by a two-step induction from the cases `n = 4` and `n = 8`, which are computed directly.
-/

open Real in
theorem OMA.solution : type_of% @OMA.S_arxiv_2108_13284.main := by
  have hub : ∀ (n : ℕ) (σ : ℕ → ℤˣ), OMA.S_arxiv_2108_13284.M n ≤
      |∑ k ∈ Finset.range (n / 4),
        (((σ k : ℤˣ) : ℤ) : ℝ) * sin ((2 * (k : ℝ) + 1) * π / n)| := by
    intro n σ
    have h := Finset.inf'_le (s := Finset.univ)
      (fun b : Fin (n / 4) → ℤˣ =>
        |∑ k : Fin (n / 4), ((b k : ℤ) : ℝ) * sin ((2 * (k : ℝ) + 1) * π / n)|)
      (Finset.mem_univ (fun k : Fin (n / 4) => σ k))
    rw [← Fin.sum_univ_eq_sum_range
      (fun k : ℕ => (((σ k : ℤˣ) : ℤ) : ℝ) * sin ((2 * (k : ℝ) + 1) * π / n)) (n / 4)]
    exact h
  have hex : ∀ n : ℕ, ∃ σ : ℕ → ℤˣ, OMA.S_arxiv_2108_13284.M n =
      |∑ k ∈ Finset.range (n / 4),
        (((σ k : ℤˣ) : ℤ) : ℝ) * sin ((2 * (k : ℝ) + 1) * π / n)| := by
    intro n
    obtain ⟨b, -, hb⟩ := Finset.exists_mem_eq_inf' (s := Finset.univ) Finset.univ_nonempty
      (fun b : Fin (n / 4) → ℤˣ =>
        |∑ k : Fin (n / 4), ((b k : ℤ) : ℝ) * sin ((2 * (k : ℝ) + 1) * π / n)|)
    refine ⟨fun k => if h : k < n / 4 then b ⟨k, h⟩ else 1, hb.trans ?_⟩
    rw [← Fin.sum_univ_eq_sum_range
      (fun k : ℕ => (((if h : k < n / 4 then b ⟨k, h⟩ else 1 : ℤˣ) : ℤ) : ℝ)
        * sin ((2 * (k : ℝ) + 1) * π / n)) (n / 4)]
    congr 1
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [dif_pos k.isLt]
  have trig : ∀ A x : ℝ, -sin (A - 3 * x) + sin (A - x) + sin (A + x) - sin (A + 3 * x)
      = 4 * sin x * sin (2 * x) * sin A := by
    intro A x
    have e3 : 3 * x = x + 2 * x := by ring
    rw [e3]
    simp only [Real.sin_sub, Real.sin_add, Real.cos_add, Real.sin_two_mul, Real.cos_two_mul]
    linear_combination (-4 * sin A * cos x) * Real.sin_sq_add_cos_sq x
  have hcnn : ∀ s : ℕ, 0 ≤ 4 * sin (π / (4 * 2 ^ s)) * sin (π / (2 * 2 ^ s)) := by
    intro s
    have hp : (1 : ℝ) ≤ 2 ^ s := one_le_pow₀ (by norm_num)
    have p1 : 0 ≤ sin (π / (4 * 2 ^ s)) :=
      Real.sin_nonneg_of_nonneg_of_le_pi (by positivity)
        (div_le_self Real.pi_pos.le (by linarith))
    have p2 : 0 ≤ sin (π / (2 * 2 ^ s)) :=
      Real.sin_nonneg_of_nonneg_of_le_pi (by positivity)
        (div_le_self Real.pi_pos.le (by linarith))
    exact mul_nonneg (mul_nonneg (by norm_num) p1) p2
  have step : ∀ s : ℕ, 2 ≤ s → OMA.S_arxiv_2108_13284.M (4 * 2 ^ s) ≤
      OMA.S_arxiv_2108_13284.M (2 ^ s) *
        (4 * sin (π / (4 * 2 ^ s)) * sin (π / (2 * 2 ^ s))) := by
    intro s hs
    obtain ⟨t, rfl⟩ : ∃ t, s = t + 2 := ⟨s - 2, by omega⟩
    obtain ⟨σ, hσ⟩ := hex (2 ^ (t + 2))
    have hN : (2 : ℕ) ^ (t + 2) = 4 * 2 ^ t := by ring
    have hd1 : (2 : ℕ) ^ (t + 2) / 4 = 2 ^ t := by
      rw [hN]
      exact Nat.mul_div_cancel_left _ (by norm_num)
    have hd2 : 4 * (2 : ℕ) ^ (t + 2) / 4 = 2 ^ (t + 2) :=
      Nat.mul_div_cancel_left _ (by norm_num)
    obtain ⟨σ', hσ'⟩ : ∃ σ' : ℕ → ℤˣ,
        ∀ j, σ' j = σ (j / 4) * (if j % 4 = 0 ∨ j % 4 = 3 then -1 else 1) :=
      ⟨_, fun _ => rfl⟩
    have s0 : ∀ q : ℕ, (((σ' (4 * q) : ℤˣ) : ℤ) : ℝ) = -(((σ q : ℤˣ) : ℤ) : ℝ) := by
      intro q
      rw [hσ', show 4 * q / 4 = q by omega, show 4 * q % 4 = 0 by omega]
      simp
    have s1 : ∀ q : ℕ, (((σ' (4 * q + 1) : ℤˣ) : ℤ) : ℝ) = (((σ q : ℤˣ) : ℤ) : ℝ) := by
      intro q
      rw [hσ', show (4 * q + 1) / 4 = q by omega, show (4 * q + 1) % 4 = 1 by omega]
      simp
    have s2 : ∀ q : ℕ, (((σ' (4 * q + 1 + 1) : ℤˣ) : ℤ) : ℝ) = (((σ q : ℤˣ) : ℤ) : ℝ) := by
      intro q
      rw [hσ', show (4 * q + 1 + 1) / 4 = q by omega, show (4 * q + 1 + 1) % 4 = 2 by omega]
      simp
    have s3 : ∀ q : ℕ,
        (((σ' (4 * q + 1 + 1 + 1) : ℤˣ) : ℤ) : ℝ) = -(((σ q : ℤˣ) : ℤ) : ℝ) := by
      intro q
      rw [hσ', show (4 * q + 1 + 1 + 1) / 4 = q by omega,
        show (4 * q + 1 + 1 + 1) % 4 = 3 by omega]
      simp
    have claim : ∀ q : ℕ,
        ∑ j ∈ Finset.range (4 * q), (((σ' j : ℤˣ) : ℤ) : ℝ) *
          sin ((2 * (j : ℝ) + 1) * π / ((4 * 2 ^ (t + 2) : ℕ) : ℝ))
        = (4 * sin (π / (4 * 2 ^ (t + 2))) * sin (π / (2 * 2 ^ (t + 2)))) *
          ∑ k ∈ Finset.range q, (((σ k : ℤˣ) : ℤ) : ℝ) *
            sin ((2 * (k : ℝ) + 1) * π / ((2 ^ (t + 2) : ℕ) : ℝ)) := by
      intro q
      induction q with
      | zero => simp
      | succ q ih =>
        have e4 : 4 * (q + 1) = 4 * q + 1 + 1 + 1 + 1 := by ring
        have key := trig ((2 * (q : ℝ) + 1) * π / ((2 ^ (t + 2) : ℕ) : ℝ))
          (π / (4 * 2 ^ (t + 2)))
        have a0 : (2 * (q : ℝ) + 1) * π / ((2 ^ (t + 2) : ℕ) : ℝ) - 3 * (π / (4 * 2 ^ (t + 2)))
            = (2 * ((4 * q : ℕ) : ℝ) + 1) * π / ((4 * 2 ^ (t + 2) : ℕ) : ℝ) := by
          push_cast
          ring
        have a1 : (2 * (q : ℝ) + 1) * π / ((2 ^ (t + 2) : ℕ) : ℝ) - π / (4 * 2 ^ (t + 2))
            = (2 * ((4 * q + 1 : ℕ) : ℝ) + 1) * π / ((4 * 2 ^ (t + 2) : ℕ) : ℝ) := by
          push_cast
          ring
        have a2 : (2 * (q : ℝ) + 1) * π / ((2 ^ (t + 2) : ℕ) : ℝ) + π / (4 * 2 ^ (t + 2))
            = (2 * ((4 * q + 1 + 1 : ℕ) : ℝ) + 1) * π / ((4 * 2 ^ (t + 2) : ℕ) : ℝ) := by
          push_cast
          ring
        have a3 : (2 * (q : ℝ) + 1) * π / ((2 ^ (t + 2) : ℕ) : ℝ) + 3 * (π / (4 * 2 ^ (t + 2)))
            = (2 * ((4 * q + 1 + 1 + 1 : ℕ) : ℝ) + 1) * π / ((4 * 2 ^ (t + 2) : ℕ) : ℝ) := by
          push_cast
          ring
        have e2x : 2 * (π / (4 * 2 ^ (t + 2))) = π / (2 * 2 ^ (t + 2)) := by ring
        rw [a0, a1, a2, a3, e2x] at key
        rw [e4, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
          Finset.sum_range_succ, Finset.sum_range_succ, ih, s0 q, s1 q, s2 q, s3 q]
        linear_combination (((σ q : ℤˣ) : ℤ) : ℝ) * key
    have h1 := hub (4 * 2 ^ (t + 2)) σ'
    have h1' := claim (2 ^ t)
    rw [← hN] at h1'
    rw [hd2, h1', abs_mul, abs_of_nonneg (hcnn (t + 2))] at h1
    rw [hd1] at hσ
    rw [← hσ] at h1
    exact h1.trans (le_of_eq (mul_comm _ _))
  have hprod : ∀ n : ℕ, ∏ k ∈ Finset.Icc 1 (n + 1 + 1), sin (π / 2 ^ k)
      = (∏ k ∈ Finset.Icc 1 n, sin (π / 2 ^ k)) * sin (π / 2 ^ (n + 1))
        * sin (π / 2 ^ (n + 1 + 1)) := by
    intro n
    rw [Finset.prod_Icc_succ_top (a := 1) (b := n + 1) (by omega),
      Finset.prod_Icc_succ_top (a := 1) (b := n) (by omega)]
  have sd : ∀ a b : ℝ, sin (a + b) - sin (a - b) = 2 * cos a * sin b := by
    intro a b
    rw [Real.sin_add, Real.sin_sub]
    ring
  have hs4 : 0 ≤ sin (π / 4) := by
    rw [Real.sin_pi_div_four]
    positivity
  have hs8 : 0 ≤ sin (π / 8) :=
    Real.sin_nonneg_of_nonneg_of_le_pi (by positivity) (by linarith [Real.pi_pos])
  have Q : ∀ t : ℕ, OMA.S_arxiv_2108_13284.M (2 ^ (t + 2)) ≤
      2 ^ t * ∏ k ∈ Finset.Icc 1 (t + 2), sin (π / 2 ^ k) := by
    intro t
    induction t using Nat.twoStepInduction with
    | zero =>
      have h := hub (2 ^ (0 + 2)) (fun _ => 1)
      have e1 : (2 : ℕ) ^ (0 + 2) / 4 = 1 := by norm_num
      rw [e1, Finset.sum_range_one] at h
      have p1 : π / 2 ^ (0 + 1) = π / 2 := by norm_num
      have p2 : π / 2 ^ (0 + 1 + 1) = π / 4 := by norm_num
      have g : (2 : ℝ) ^ 0 * (1 * 1 * sin (π / 4)) = sin (π / 4) := by ring
      rw [hprod 0, Finset.Icc_eq_empty (a := 1) (b := 0) (by norm_num), Finset.prod_empty,
        p1, p2, Real.sin_pi_div_two, g]
      refine h.trans (le_of_eq ?_)
      rw [← abs_of_nonneg hs4]
      congr 1
      norm_num
    | one =>
      have h := hub (2 ^ (1 + 2)) (fun k => if k = 0 then -1 else 1)
      have e1 : (2 : ℕ) ^ (1 + 2) / 4 = 1 + 1 := by norm_num
      rw [e1, Finset.sum_range_succ, Finset.sum_range_one] at h
      have hd := sd (π / 4) (π / 8)
      rw [show π / 4 + π / 8 = 3 * π / 8 by ring, show π / 4 - π / 8 = π / 8 by ring,
        Real.cos_pi_div_four, ← Real.sin_pi_div_four] at hd
      have p0 : π / 2 ^ 1 = π / 2 := by norm_num
      have p1 : π / 2 ^ (1 + 1) = π / 4 := by norm_num
      have p2 : π / 2 ^ (1 + 1 + 1) = π / 8 := by norm_num
      have hnn : 0 ≤ sin (3 * π / 8) - sin (π / 8) := by
        rw [hd]
        exact mul_nonneg (mul_nonneg (by norm_num) hs4) hs8
      have g : (2 : ℝ) ^ 1 * (sin (π / 2) * sin (π / 4) * sin (π / 8))
          = sin (3 * π / 8) - sin (π / 8) := by
        rw [hd, Real.sin_pi_div_two]
        ring
      rw [hprod 1, Finset.Icc_self, Finset.prod_singleton, p0, p1, p2, g]
      refine h.trans (le_of_eq ?_)
      rw [← abs_of_nonneg hnn]
      congr 1
      norm_num
      ring
    | more t ih _ =>
      have e : (2 : ℕ) ^ (t + 2 + 2) = 4 * 2 ^ (t + 2) := by ring
      have a1 : π / 2 ^ (t + 2 + 1) = π / (2 * 2 ^ (t + 2)) := by ring
      have a2 : π / 2 ^ (t + 2 + 1 + 1) = π / (4 * 2 ^ (t + 2)) := by ring
      rw [e, hprod (t + 2), a1, a2]
      calc OMA.S_arxiv_2108_13284.M (4 * 2 ^ (t + 2))
          ≤ OMA.S_arxiv_2108_13284.M (2 ^ (t + 2)) *
            (4 * sin (π / (4 * 2 ^ (t + 2))) * sin (π / (2 * 2 ^ (t + 2)))) :=
            step (t + 2) (by omega)
        _ ≤ (2 ^ t * ∏ k ∈ Finset.Icc 1 (t + 2), sin (π / 2 ^ k)) *
            (4 * sin (π / (4 * 2 ^ (t + 2))) * sin (π / (2 * 2 ^ (t + 2)))) :=
            mul_le_mul_of_nonneg_right ih (hcnn (t + 2))
        _ = 2 ^ (t + 2) * ((∏ k ∈ Finset.Icc 1 (t + 2), sin (π / 2 ^ k)) *
            sin (π / (2 * 2 ^ (t + 2))) * sin (π / (4 * 2 ^ (t + 2)))) := by ring
  refine ⟨step, ?_⟩
  intro s hs
  obtain ⟨t, rfl⟩ : ∃ t, s = t + 2 := ⟨s - 2, by omega⟩
  rw [Nat.add_sub_cancel]
  exact Q t
