import OMAStatements.S_mo_429876
import Mathlib

/-!
The statement is false. Take m = 2, ε = 1/2, N = 4M + 4 where M is the allowed dimension bound,
x 0 = 0 and x 1 the point with every coordinate 1/2. Then ρ(x 0, x 1)^2 = N/4, while in any
`Tor n` every coordinate distance is at most 1/2, so ρ(f x 0, f x 1)^2 ≤ n/4. The lower JL
inequality would give N/16 ≤ n/4, i.e. N ≤ 4n ≤ 4M, a contradiction.
-/

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_429876.main) := by
  rintro ⟨C, -, hC⟩
  let p : AddCircle (1:ℝ) := ((1/2 : ℝ) : AddCircle (1:ℝ))
  have hp : ‖p‖ = 1/2 := by
    have := AddCircle.norm_half_period_eq 1
    rw [abs_one] at this
    exact this
  obtain ⟨M, hM⟩ : ∃ M, M = ⌈C * Real.log ((2:ℕ):ℝ) / (1/2:ℝ)^2⌉₊ := ⟨_, rfl⟩
  let x : Fin 2 → OMA.S_mo_429876.Tor (4 * M + 4) := ![0, fun _ => p]
  obtain ⟨n, hn, f, hf⟩ := hC 2 (4 * M + 4) le_rfl (1/2) (by norm_num) (by norm_num) x
  rw [← hM] at hn
  have h := (hf 0 1).1
  have hS1 : ∑ k : Fin (4 * M + 4), dist (x 0 k) (x 1 k) ^ 2 = ((4 * M + 4 : ℕ) : ℝ) / 4 := by
    have e1 : ∀ k : Fin (4 * M + 4), dist (x 0 k) (x 1 k) = 1/2 := by
      intro k
      show dist 0 p = 1/2
      rw [dist_zero_left, hp]
    simp only [e1, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring
  have hS2 : ∀ u v : OMA.S_mo_429876.Tor n, ∑ k : Fin n, dist (u k) (v k) ^ 2 ≤ (n : ℝ) / 4 := by
    intro u v
    have hk : ∀ k ∈ Finset.univ, dist (u k) (v k) ^ 2 ≤ (1/2 : ℝ)^2 := by
      intro k _
      apply pow_le_pow_left₀ dist_nonneg
      rw [dist_eq_norm]
      have := AddCircle.norm_le_half_period 1 (x := u k - v k) one_ne_zero
      rwa [abs_one] at this
    calc ∑ k : Fin n, dist (u k) (v k) ^ 2 ≤ ∑ _k : Fin n, (1/2 : ℝ)^2 := Finset.sum_le_sum hk
      _ = (n : ℝ) / 4 := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        ring
  unfold OMA.S_mo_429876.rho at h
  rw [hS1] at h
  have h2 := pow_le_pow_left₀ (mul_nonneg (by norm_num) (Real.sqrt_nonneg _)) h 2
  rw [mul_pow, Real.sq_sqrt (by positivity : (0:ℝ) ≤ ((4 * M + 4 : ℕ) : ℝ) / 4),
    Real.sq_sqrt (Finset.sum_nonneg fun k _ => sq_nonneg (dist (f (x 0) k) (f (x 1) k)))] at h2
  have h3 := hS2 (f (x 0)) (f (x 1))
  have h4 : ((4 * M + 4 : ℕ) : ℝ) ≤ 4 * n := by linarith
  have h5 : 4 * M + 4 ≤ 4 * n := by exact_mod_cast h4
  omega
