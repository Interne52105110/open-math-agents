import OMAStatements.S_arxiv_2012_02244
import Mathlib

/-!
Part (1): the derivative of `t ↦ H(q t, p t)` is computed term by term; it equals
`∑ p_i F_i + ∑ e_i (p_i - p_{i+1}) + c (p_0 - p_last)`, which vanishes after reindexing the
`exp(q_{i-1} - q_i)` part of the force (shift by one index). Hence `H` is constant.
Part (2): `Δ' = p_0 - p_last`, `(a - b)^2 ≤ 2 (a^2 + b^2) ≤ 2 ∑ p_i^2`, and the exponential sum is
nonnegative, so `(Δ')^2 ≤ 4 (H - c Δ) = 4 (h_0 - c Δ)`.
-/

open OMA.S_arxiv_2012_02244 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2012_02244.main := by
  intro N _ hN c _ q p hq hp
  obtain ⟨M, rfl⟩ : ∃ M, N = M + 1 := ⟨N - 1, by omega⟩
  -- reindexing lemma (shift by one)
  have reindex : ∀ (g : Fin (M + 1) → Fin (M + 1) → ℝ),
      ∑ i : Fin (M + 1), (if h : 0 < i.val then g ⟨i.val - 1, by omega⟩ i else 0) =
      ∑ i : Fin (M + 1), (if h : i.val + 1 < M + 1 then g i ⟨i.val + 1, h⟩ else 0) := by
    intro g
    rw [Fin.sum_univ_succ, Fin.sum_univ_castSucc]
    have h0 : ¬ (0 < ((0 : Fin (M + 1)) : ℕ)) := by simp
    have hl : ¬ ((Fin.last M : ℕ) + 1 < M + 1) := by simp
    simp only [dif_neg h0, dif_neg hl, zero_add, add_zero]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    have h1 : 0 < (j.succ : ℕ) := by simp
    have h2 : (j.castSucc : ℕ) + 1 < M + 1 := by simp
    rw [dif_pos h1, dif_pos h2]
    congr 1
  -- the algebraic identity
  have key : ∀ (Q P : Fin (M + 1) → ℝ),
      ∑ i, P i * force (M + 1) c Q i +
        ∑ i : Fin (M + 1), (if h : i.val + 1 < M + 1 then
          Real.exp (Q i - Q ⟨i.val + 1, h⟩) * (P i - P ⟨i.val + 1, h⟩) else 0) +
        c * (P 0 - P (lastIdx (M + 1))) = 0 := by
    intro Q P
    have S2 : ∑ i : Fin (M + 1), P i *
          (if h : 0 < i.val then Real.exp (Q ⟨i.val - 1, by omega⟩ - Q i) else 0) =
        ∑ i : Fin (M + 1), (if h : i.val + 1 < M + 1 then
          P ⟨i.val + 1, h⟩ * Real.exp (Q i - Q ⟨i.val + 1, h⟩) else 0) := by
      calc ∑ i : Fin (M + 1), P i *
            (if h : 0 < i.val then Real.exp (Q ⟨i.val - 1, by omega⟩ - Q i) else 0)
          = ∑ i : Fin (M + 1), (if h : 0 < i.val then
              P i * Real.exp (Q ⟨i.val - 1, by omega⟩ - Q i) else 0) := by
            refine Finset.sum_congr rfl (fun i _ => ?_)
            split_ifs <;> simp
        _ = _ := reindex (fun a b => P b * Real.exp (Q a - Q b))
    have S3 : ∑ i : Fin (M + 1), P i * (if i.val = 0 then -c else 0) = P 0 * -c := by
      rw [Finset.sum_eq_single (0 : Fin (M + 1))]
      · have h0 : ((0 : Fin (M + 1)) : ℕ) = 0 := by simp
        rw [if_pos h0]
      · intro b _ hb
        have hb' : ¬ (b.val = 0) := fun h => hb (Fin.ext (by simp [h]))
        rw [if_neg hb', mul_zero]
      · intro h
        exact absurd (Finset.mem_univ _) h
    have S4 : ∑ i : Fin (M + 1), P i * (if i.val + 1 = M + 1 then c else 0) =
        P (lastIdx (M + 1)) * c := by
      rw [Finset.sum_eq_single (lastIdx (M + 1))]
      · have hl : (lastIdx (M + 1)).val + 1 = M + 1 := by simp [lastIdx]
        rw [if_pos hl]
      · intro b _ hb
        have hb' : ¬ (b.val + 1 = M + 1) := fun h => hb (Fin.ext (by simp [lastIdx]; omega))
        rw [if_neg hb', mul_zero]
      · intro h
        exact absurd (Finset.mem_univ _) h
    have T : ∑ i : Fin (M + 1), P i *
          (if h : i.val + 1 < M + 1 then -Real.exp (Q i - Q ⟨i.val + 1, h⟩) else 0) +
        ∑ i : Fin (M + 1), (if h : i.val + 1 < M + 1 then
          P ⟨i.val + 1, h⟩ * Real.exp (Q i - Q ⟨i.val + 1, h⟩) else 0) +
        ∑ i : Fin (M + 1), (if h : i.val + 1 < M + 1 then
          Real.exp (Q i - Q ⟨i.val + 1, h⟩) * (P i - P ⟨i.val + 1, h⟩) else 0) = 0 := by
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_eq_zero (fun i _ => ?_)
      split_ifs <;> ring
    simp only [force, mul_add, Finset.sum_add_distrib]
    linear_combination T + S2 + S3 + S4
  -- derivatives of the pieces
  have hsq : ∀ t, HasDerivAt (fun s => ∑ i, p s i ^ 2)
      (∑ i, 2 * (p t i * force (M + 1) c (q t) i)) t := by
    intro t
    apply HasDerivAt.fun_sum
    intro i _
    have hf : (fun s => p s i ^ 2) = (fun s => p s i * p s i) := by
      funext s
      ring
    rw [hf]
    exact ((hp t i).mul (hp t i)).congr_deriv (by ring)
  have hE : ∀ t, HasDerivAt
      (fun s => ∑ i : Fin (M + 1),
        (if h : i.val + 1 < M + 1 then Real.exp (q s i - q s ⟨i.val + 1, h⟩) else 0))
      (∑ i : Fin (M + 1), (if h : i.val + 1 < M + 1 then
          Real.exp (q t i - q t ⟨i.val + 1, h⟩) * (p t i - p t ⟨i.val + 1, h⟩) else 0)) t := by
    intro t
    apply HasDerivAt.fun_sum
    intro i _
    by_cases h : i.val + 1 < M + 1
    · simp only [dif_pos h]
      exact ((hq t i).sub (hq t _)).exp
    · simp only [dif_neg h]
      exact hasDerivAt_const t 0
  have hC : ∀ t, HasDerivAt (fun s => c * (q s 0 - q s (lastIdx (M + 1))))
      (c * (p t 0 - p t (lastIdx (M + 1)))) t :=
    fun t => ((hq t 0).sub (hq t _)).const_mul c
  have hd : ∀ t, HasDerivAt (fun s => H (M + 1) c (q s) (p s)) 0 t := by
    intro t
    have h1 := (((hsq t).const_mul (1 / 2)).add (hE t)).add (hC t)
    have h2 := key (q t) (p t)
    exact h1.congr_deriv (by rw [← Finset.mul_sum]; linear_combination h2)
  have hconst : ∀ t, H (M + 1) c (q t) (p t) = H (M + 1) c (q 0) (p 0) := by
    intro t
    exact is_const_of_deriv_eq_zero (fun s => (hd s).differentiableAt)
      (fun s => (hd s).deriv) t 0
  refine ⟨hconst, fun t => ?_⟩
  -- Part (2)
  have hder : deriv (fun s => q s 0 - q s (lastIdx (M + 1))) t =
      p t 0 - p t (lastIdx (M + 1)) := ((hq t 0).sub (hq t _)).deriv
  rw [hder]
  have hne : (0 : Fin (M + 1)) ≠ lastIdx (M + 1) := by
    intro h
    have h' := congrArg Fin.val h
    simp [lastIdx] at h'
    omega
  have hpair : p t 0 ^ 2 + p t (lastIdx (M + 1)) ^ 2 ≤ ∑ i, p t i ^ 2 := by
    have h1 := Finset.sum_le_sum_of_subset_of_nonneg (f := fun i => p t i ^ 2)
      (Finset.subset_univ {0, lastIdx (M + 1)}) (fun i _ _ => sq_nonneg (p t i))
    rw [Finset.sum_pair hne] at h1
    exact h1
  have hexp : 0 ≤ ∑ i : Fin (M + 1),
      (if h : i.val + 1 < M + 1 then Real.exp (q t i - q t ⟨i.val + 1, h⟩) else 0) := by
    refine Finset.sum_nonneg (fun i _ => ?_)
    split_ifs
    · exact (Real.exp_pos _).le
    · exact le_rfl
  have hab := sq_nonneg (p t 0 + p t (lastIdx (M + 1)))
  have hHt : H (M + 1) c (q t) (p t) = 1 / 2 * ∑ i, p t i ^ 2 +
      ∑ i : Fin (M + 1),
        (if h : i.val + 1 < M + 1 then Real.exp (q t i - q t ⟨i.val + 1, h⟩) else 0) +
      c * (q t 0 - q t (lastIdx (M + 1))) := rfl
  rw [← hconst t, hHt]
  linarith [hab, hpair, hexp]
