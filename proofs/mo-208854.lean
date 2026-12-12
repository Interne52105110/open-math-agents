import OMAStatements.S_mo_208854
import Mathlib

/-!
Separate the Fourier sum coordinate by coordinate. Each two-bit
sum has absolute value two, so every normalized coefficient has
modulus two to the negative dimension. Evaluate the constant sums.
-/

theorem OMA.solution : type_of% @OMA.S_mo_208854.main := by
  intro θ hθ h1 r p
  have hd : 0 < 2-θ := by linarith
  have hr : 1/r = (2-θ)/2 := by unfold r; rw [one_div, inv_div]
  refine ⟨?_, ?_, ?_⟩
  · refine ⟨(lt_div_iff₀ hd).2 (by linarith), (div_lt_iff₀ hd).2 (by linarith),
      (lt_div_iff₀ hθ).2 (by linarith), ?_, ?_⟩
    · rw [hr]; ring
    · rw [hr, show 1/p = θ/2 by unfold p; rw [one_div, inv_div]]
      ring
  · intro k chi f ft
    let B := Fin k → Bool
    let s (x y : Bool) : ℝ := if x && y then -1 else 1
    let t (a b x y : Bool) := s x y * s a x * s b y
    have bit (a b : Bool) : |∑ x : Bool, ∑ y : Bool, t a b x y| = 2 := by
      cases a <;> cases b <;> norm_num [Fintype.sum_bool, t, s]
    have af (q : B × B) : |f q| = 1 := by
      unfold f chi
      rw [Finset.abs_prod]
      apply Finset.prod_eq_one
      intro i _
      split <;> norm_num
    have atf (q : B × B) : |ft q| = ((2 : ℝ)^k)⁻¹ := by
      have sep : (∑ z : B × B, f z * chi q.1 z.1 * chi q.2 z.2) =
          ∏ i : Fin k, ∑ x : Bool, ∑ y : Bool, t (q.1 i) (q.2 i) x y := by
        rw [Fintype.sum_prod_type, Fintype.prod_sum]
        apply Finset.sum_congr rfl
        intro x _
        rw [Fintype.prod_sum]
        apply Finset.sum_congr rfl
        intro y _
        unfold f chi
        rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
      unfold ft
      rw [sep, abs_mul, abs_of_pos (by positivity : 0 < ((4 : ℝ)^k)⁻¹), Finset.abs_prod]
      simp only [bit, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      rw [show (4 : ℝ) = 2*2 by norm_num, mul_pow, mul_inv_rev, mul_assoc,
        inv_mul_cancel₀ (by positivity : (2 : ℝ)^k ≠ 0), mul_one]
    have card : (Fintype.card (B × B) : ℝ) = 4^k := by
      simp [B, ← mul_pow]
    have four : (4 : ℝ)^k = (2^k : ℝ)*(2^k : ℝ) := by rw [← mul_pow]; norm_num
    have nz : (4 : ℝ)^k ≠ 0 := by positivity
    change (Fintype.card ((Fin k → Bool) × (Fin k → Bool)) : ℝ) = 4^k at card
    simp only [af, atf, Real.one_rpow, one_pow, Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul, card, mul_one, inv_mul_cancel₀ nz]
    refine ⟨True.intro, ?_, ?_⟩
    · rw [four, inv_pow, sq, mul_inv_cancel₀ (by positivity)]
    · have e : (4 : ℝ)^k * (((2 : ℝ)^k)⁻¹)^r = ((2 : ℝ)^k) ^ ((2 : ℝ)-r) := by
        rw [Real.rpow_sub (by positivity), Real.rpow_two, Real.inv_rpow (by positivity),
          div_eq_mul_inv, sq, four]
      rw [e, ← Real.rpow_mul (by positivity), Real.rpow_natCast_mul (by norm_num : (0 : ℝ) ≤ 2)]
      have rp : 0 < r := by unfold r; positivity
      rw [show (2-r)*(1/r) = 1-θ by
        rw [sub_mul, show r * (1/r) = 1 by rw [one_div, mul_inv_cancel₀ rp.ne'], hr]; ring]
  · intro C
    obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt C
      (Real.one_lt_rpow (by norm_num : (1 : ℝ) < 2) (sub_pos.mpr h1))
    exact ⟨k, by rw [mul_comm, Real.rpow_mul_natCast (by norm_num : (0 : ℝ) ≤ 2)]; exact hk⟩
