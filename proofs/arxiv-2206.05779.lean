import OMAStatements.S_arxiv_2206_05779
import Mathlib

/-!
Every point has an oracle (dyadic floors at precision n + 1). Fix x, ε, a precision n with
2 (1/2)^n < ε, the canonical oracle o of x, the answer q of run n o and the finite length N
from hfinite. Each answer o j with j < N has a positive slack error j - dist (o j) x; take δ
below all of them. For y within δ of x, the oracle equal to o below N and to the canonical
oracle of y afterwards names y, and run n returns the same q on it, so f y and f x are both
within (1/2)^n of value q.
-/

theorem OMA.solution : type_of% @OMA.S_arxiv_2206_05779.main := by
  intro k S f run hfinite hcorrect
  obtain ⟨can, hcan⟩ : ∃ can : (Fin k → ℝ) → ℕ → Fin k → OMA.S_arxiv_2206_05779.Dyad,
      ∀ y, OMA.S_arxiv_2206_05779.IsOracle y (can y) := by
    refine ⟨fun y n i => (⌊y i * 2 ^ (n + 1)⌋, n + 1), ?_⟩
    intro y n
    have hpos : (0 : ℝ) < OMA.S_arxiv_2206_05779.error n := by
      unfold OMA.S_arxiv_2206_05779.error
      positivity
    rw [dist_pi_lt_iff hpos]
    intro i
    rw [Real.dist_eq]
    show |((⌊y i * 2 ^ (n + 1)⌋ : ℤ) : ℝ) / (2 : ℝ) ^ (n + 1) - y i| < ((1 : ℝ) / 2) ^ n
    have hP : (0 : ℝ) < 2 ^ (n + 1) := by positivity
    have hf1 := Int.floor_le (y i * 2 ^ (n + 1))
    have hf2 := Int.lt_floor_add_one (y i * 2 ^ (n + 1))
    have hw : ((⌊y i * 2 ^ (n + 1)⌋ : ℤ) : ℝ) / (2 : ℝ) ^ (n + 1) * 2 ^ (n + 1)
        = ((⌊y i * 2 ^ (n + 1)⌋ : ℤ) : ℝ) := div_mul_cancel₀ _ (ne_of_gt hP)
    have he : ((1 : ℝ) / 2) ^ n * 2 ^ (n + 1) = 2 := by
      rw [pow_succ, ← mul_assoc, ← mul_pow]
      norm_num
    have hE : (0 : ℝ) < ((1 : ℝ) / 2) ^ n := by positivity
    have hlo : 0 ≤ y i - ((⌊y i * 2 ^ (n + 1)⌋ : ℤ) : ℝ) / (2 : ℝ) ^ (n + 1) := by
      nlinarith
    have hhi : y i - ((⌊y i * 2 ^ (n + 1)⌋ : ℤ) : ℝ) / (2 : ℝ) ^ (n + 1) < ((1 : ℝ) / 2) ^ n := by
      nlinarith
    rw [abs_lt]
    constructor <;> linarith
  have hdelta : ∀ (s : ℕ → ℝ), (∀ j, 0 < s j) → ∀ N : ℕ, ∃ δ > 0, ∀ j < N, δ ≤ s j := by
    intro s hs N
    induction N with
    | zero => exact ⟨1, one_pos, fun j hj => absurd hj (Nat.not_lt_zero j)⟩
    | succ N ih =>
      obtain ⟨δ, hδ, hδs⟩ := ih
      refine ⟨min δ (s N), lt_min hδ (hs N), fun j hj => ?_⟩
      by_cases h : j < N
      · exact (min_le_left _ _).trans (hδs j h)
      · have hjN : j = N := by omega
        rw [hjN]
        exact min_le_right _ _
  rw [Metric.continuous_iff]
  intro x ε hε
  obtain ⟨n, hn⟩ : ∃ n : ℕ, ((1 : ℝ) / 2) ^ n < ε / 2 :=
    exists_pow_lt_of_lt_one (by positivity) (by norm_num)
  obtain ⟨q, hq, hqx⟩ := hcorrect x (can x.val) (hcan x.val) n
  obtain ⟨N, hN⟩ := hfinite n (can x.val) q hq
  obtain ⟨δ, hδ, hδs⟩ := hdelta
    (fun j => OMA.S_arxiv_2206_05779.error j -
      dist (OMA.S_arxiv_2206_05779.value (can x.val j)) x.val)
    (fun j => sub_pos.2 (hcan x.val j)) N
  refine ⟨δ, hδ, fun y hy => ?_⟩
  rw [Subtype.dist_eq] at hy
  obtain ⟨other, hoth1, hoth2⟩ : ∃ other : ℕ → Fin k → OMA.S_arxiv_2206_05779.Dyad,
      (∀ j < N, other j = can x.val j) ∧ (∀ j, ¬ j < N → other j = can y.val j) :=
    ⟨fun j => if j < N then can x.val j else can y.val j, fun j hj => if_pos hj,
      fun j hj => if_neg hj⟩
  have hother : OMA.S_arxiv_2206_05779.IsOracle y.val other := by
    intro j
    by_cases hj : j < N
    · rw [hoth1 j hj]
      have h1 := hδs j hj
      have h2 := dist_triangle (OMA.S_arxiv_2206_05779.value (can x.val j)) x.val y.val
      have h3 := dist_comm x.val y.val
      linarith
    · rw [hoth2 j hj]
      exact hcan y.val j
  have hrun : run n other = some q := hN other hoth1
  obtain ⟨q', hq', hq'y⟩ := hcorrect y other hother n
  rw [hrun] at hq'
  obtain rfl := Option.some.inj hq'
  have h1 := dist_triangle (f y) (OMA.S_arxiv_2206_05779.value q) (f x)
  have h2 := dist_comm (f y) (OMA.S_arxiv_2206_05779.value q)
  have he : OMA.S_arxiv_2206_05779.error n = ((1 : ℝ) / 2) ^ n := rfl
  linarith
