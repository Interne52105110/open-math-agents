import OMAStatements.S_mo_124851
import Mathlib

/-!
Repeated squaring starting from two grows at least linearly.
For any positive argument the series terms are eventually increasing
and positive, so they cannot converge to zero.
-/

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_124851.main) := by
  intro h
  let a : ℕ → ℝ := fun n => 2 ^ (2 ^ n : ℕ)
  have ha (n : ℕ) : a (n + 1) = a n ^ 2 := by
    unfold a
    rw [pow_succ, pow_mul]
  have hg (n : ℕ) : (n : ℝ) + 2 ≤ a n := by
    induction n with
    | zero => norm_num [a]
    | succ n ih =>
      rw [ha, Nat.cast_succ]
      nlinarith [sq_nonneg (a n - 1)]
  obtain ⟨r, f, k, F, hr, hf⟩ := h (Polynomial.X ^ 2) a (by
    intro n
    simpa using ha n)
  let x := r / 2
  have hx : 0 < x := half_pos hr
  have ht := (hf x (by rw [abs_of_pos hx]; exact half_lt_self hr)).1.summable.tendsto_atTop_zero
  obtain ⟨N, hN⟩ := exists_nat_gt (1 / x)
  have hp (n : ℕ) : 0 < a n * x ^ n := by
    have : 0 < a n := lt_of_lt_of_le (by positivity) (hg n)
    positivity
  have hb (n : ℕ) (hn : N ≤ n) : a N * x ^ N ≤ a n * x ^ n := by
    induction n, hn using Nat.le_induction with
    | base => exact le_rfl
    | succ n hn ih =>
      have hle : (N : ℝ) ≤ n := by exact_mod_cast hn
      have hm : 1 ≤ a n * x := (div_le_iff₀ hx).mp (by linarith [hg n])
      refine ih.trans ?_
      rw [ha, pow_succ x]
      calc
        _ ≤ a n * x ^ n * (a n * x) := le_mul_of_one_le_right (hp n).le hm
        _ = _ := by ring
  obtain ⟨n, hn, hlt⟩ := ((Filter.eventually_ge_atTop N).and
    (ht.eventually (gt_mem_nhds (hp N)))).exists
  exact hlt.not_ge (hb n hn)
