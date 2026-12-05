import OMAStatements.S_mo_366975
import Mathlib

/-!
Inside a small ball around the origin take p = (0, -e, 0) and q = (0, e, 0).
Both r0 = (e, 0, 0) and r1 = (5e/4, 0, 3e/4) are common causal upper bounds.
A join j = (t, x, y) must satisfy x = y = 0 and t = e (from p, q below j and j below r0),
and then j is not below r1.
-/

open OMA.S_mo_366975 in
theorem OMA.solution : type_of% @OMA.S_mo_366975.main := by
  intro U hU
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp hU
  have hmem : ∀ a b c : ℝ, -δ < a → a < δ → -δ < b → b < δ → -δ < c → c < δ →
      ((a, b, c) : Minkowski) ∈ U := by
    intro a b c h1 h2 h3 h4 h5 h6
    apply hball
    rw [Metric.mem_ball, Prod.dist_eq, Prod.dist_eq, Real.dist_eq, Real.dist_eq, Real.dist_eq]
    simp only [Prod.fst_zero, Prod.snd_zero, sub_zero]
    exact max_lt (abs_lt.mpr ⟨h1, h2⟩) (max_lt (abs_lt.mpr ⟨h3, h4⟩) (abs_lt.mpr ⟨h5, h6⟩))
  obtain ⟨ε, hε0, hεδ⟩ : ∃ ε : ℝ, 0 < ε ∧ 2 * ε < δ := ⟨δ / 4, by positivity, by linarith⟩
  have hp : ((0, -ε, 0) : Minkowski) ∈ U :=
    hmem _ _ _ (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)
  have hq : ((0, ε, 0) : Minkowski) ∈ U :=
    hmem _ _ _ (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)
  have hr0 : ((ε, 0, 0) : Minkowski) ∈ U :=
    hmem _ _ _ (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)
  have hr1 : ((5 * ε / 4, 0, 3 * ε / 4) : Minkowski) ∈ U :=
    hmem _ _ _ (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)
  have hpr0 : causal (0, -ε, 0) (ε, 0, 0) := by
    simp only [causal]
    exact ⟨hε0.le, le_of_eq (by ring)⟩
  have hqr0 : causal (0, ε, 0) (ε, 0, 0) := by
    simp only [causal]
    exact ⟨hε0.le, le_of_eq (by ring)⟩
  have hpr1 : causal (0, -ε, 0) (5 * ε / 4, 0, 3 * ε / 4) := by
    simp only [causal]
    exact ⟨by linarith, le_of_eq (by ring)⟩
  have hqr1 : causal (0, ε, 0) (5 * ε / 4, 0, 3 * ε / 4) := by
    simp only [causal]
    exact ⟨by linarith, le_of_eq (by ring)⟩
  refine ⟨(0, -ε, 0), hp, (0, ε, 0), hq, ⟨(ε, 0, 0), hr0, hpr0, hqr0⟩, ?_⟩
  rintro ⟨⟨t, x, y⟩, -, hpj, hqj, hjr⟩
  have h0 := hjr (ε, 0, 0) hr0 hpr0 hqr0
  have h1 := hjr (5 * ε / 4, 0, 3 * ε / 4) hr1 hpr1 hqr1
  simp only [causal] at hpj hqj h0 h1
  obtain ⟨hp1, hp2⟩ := hpj
  obtain ⟨-, hq2⟩ := hqj
  obtain ⟨h01, -⟩ := h0
  obtain ⟨-, h12⟩ := h1
  have hs : x ^ 2 + y ^ 2 + ε ^ 2 ≤ t ^ 2 := by nlinarith
  have ht : t = ε := by nlinarith [sq_nonneg x, sq_nonneg y]
  subst ht
  have hy2 : y ^ 2 = 0 := le_antisymm (by nlinarith [sq_nonneg x]) (sq_nonneg y)
  have hy : y = 0 := pow_eq_zero_iff (n := 2) (by norm_num) |>.mp hy2
  subst hy
  nlinarith [sq_nonneg x, mul_pos hε0 hε0]
