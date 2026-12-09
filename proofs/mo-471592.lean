import OMAStatements.S_mo_471592
import Mathlib

/-!
The maximum of a quadratic moves from the interior to the left endpoint.
The perturbation is linear, so its three Sobolev integrals reduce to scalar limits.
-/

open OMA.S_mo_471592 Filter Topology MeasureTheory Set in
theorem OMA.solution : type_of% @OMA.S_mo_471592.main := by
  let F (t x : ℝ) := t * x - x ^ 2
  let t (n : ℕ) := (1 / 2 : ℝ) ^ n
  have ht : Tendsto t atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have hpos (n : ℕ) : 0 < t n := pow_pos (by norm_num) _
  have hle (n : ℕ) : t n ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  have d (a : ℝ) : deriv (F a) = fun x => a - 2*x := by
    funext x
    unfold F
    rw [deriv_fun_sub (by fun_prop) (by fun_prop), deriv_const_mul_id]
    norm_num
  have dd (a : ℝ) : deriv (deriv (F a)) = fun _ => -2 := by
    rw [d]
    funext x
    rw [deriv_const_sub, deriv_const_mul_id]
  refine ⟨F 0, fun n => F (t n), fun n => F (t n) (t n / 2), 0, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · unfold F
    fun_prop
  · intro n
    unfold F
    fun_prop
  · intro x _ _
    rw [dd]
    norm_num
  · intro k hk
    interval_cases k
    · simp only [iteratedDeriv_zero]
      have h (n : ℕ) (x : ℝ) : (F (t n) x - F 0 x)^2 = t n ^ 2 * x^2 := by unfold F; ring
      simp only [h, integral_const_mul]
      simpa using (ht.pow 2).mul_const (∫ x in interval, x ^ 2)
    · simp only [iteratedDeriv_one, d]
      have h (n : ℕ) (x : ℝ) : (t n - 2*x - (0 - 2*x))^2 = t n ^ 2 := by ring
      simp only [h, setIntegral_const, smul_eq_mul]
      simpa using (ht.pow 2).const_mul (volume.real interval)
    · simp [iteratedDeriv_succ, dd]
  · intro n
    refine ⟨t n / 2, ⟨⟨by linarith [hpos n], by linarith [hle n]⟩, ?_, ?_⟩, rfl⟩
    · rw [d]
      ring
    · rw [dd]
      norm_num
  · unfold F
    simpa using (ht.mul (ht.div_const 2)).sub ((ht.div_const 2).pow 2)
  · have he : indexOneValues (F 0) = ∅ := by
      apply Set.eq_empty_iff_forall_notMem.mpr
      rintro y ⟨x, ⟨hx, h, _⟩, _⟩
      rw [d] at h
      linarith [hx.1]
    simp [he]
