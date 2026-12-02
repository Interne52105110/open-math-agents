import OMAStatements.S_mo_407866
import Mathlib

/-!
Self-adjointness is integration by parts twice over one period: the boundary terms cancel because
the functions and their derivatives are periodic. For the second part, given k > 0 take a natural
number n > k and the section sin (n x): its second derivative is -n^2 sin (n x), so the pairing
equals (k - n^2) times the integral of sin^2 (n x) over a period, which is pi, hence negative.
-/

open OMA.S_mo_407866 in
theorem OMA.solution : type_of% @OMA.S_mo_407866.main := by
  constructor
  · rintro f g ⟨hf, hfp⟩ ⟨hg, hgp⟩
    obtain ⟨hf1, hf'⟩ := contDiff_infty_iff_deriv.mp hf
    obtain ⟨hf2, hf''⟩ := contDiff_infty_iff_deriv.mp hf'
    obtain ⟨hg1, hg'⟩ := contDiff_infty_iff_deriv.mp hg
    obtain ⟨hg2, hg''⟩ := contDiff_infty_iff_deriv.mp hg'
    have hfp' : deriv f period = deriv f 0 := by
      have h := deriv_comp_add_const f period 0
      rw [zero_add] at h
      rw [← h]
      congr 1
      exact funext hfp
    have hgp' : deriv g period = deriv g 0 := by
      have h := deriv_comp_add_const g period 0
      rw [zero_add] at h
      rw [← h]
      congr 1
      exact funext hgp
    have hf0 : f period = f 0 := by
      have h := hfp 0
      rw [zero_add] at h
      exact h
    have hg0 : g period = g 0 := by
      have h := hgp 0
      rw [zero_add] at h
      exact h
    have ibp1 := intervalIntegral.integral_mul_deriv_eq_deriv_mul (a := 0) (b := period)
      (u := g) (v := deriv f) (u' := deriv g) (v' := deriv (deriv f))
      (fun x _ => (hg1 x).hasDerivAt) (fun x _ => (hf2 x).hasDerivAt)
      (hg'.continuous.intervalIntegrable _ _) (hf''.continuous.intervalIntegrable _ _)
    have ibp2 := intervalIntegral.integral_mul_deriv_eq_deriv_mul (a := 0) (b := period)
      (u := f) (v := deriv g) (u' := deriv f) (v' := deriv (deriv g))
      (fun x _ => (hf1 x).hasDerivAt) (fun x _ => (hg2 x).hasDerivAt)
      (hf'.continuous.intervalIntegrable _ _) (hg''.continuous.intervalIntegrable _ _)
    have e1 : (fun x => deriv (deriv f) x * g x) = fun x => g x * deriv (deriv f) x :=
      funext fun x => mul_comm _ _
    have e2 : (fun x => deriv g x * deriv f x) = fun x => deriv f x * deriv g x :=
      funext fun x => mul_comm _ _
    show ∫ x in (0 : ℝ)..period, deriv (deriv f) x * g x =
      ∫ x in (0 : ℝ)..period, f x * deriv (deriv g) x
    rw [e1, ibp1, ibp2, e2, hfp', hgp', hf0, hg0]
    ring
  · rintro ⟨k, hk, h⟩
    obtain ⟨n, hn⟩ := exists_nat_gt k
    have hnpos : (0 : ℝ) < n := lt_trans hk hn
    have hn0 : 0 < n := by exact_mod_cast hnpos
    have hn1 : (1 : ℝ) ≤ n := Nat.one_le_cast.mpr (Nat.succ_le_of_lt hn0)
    have hc : (n : ℝ) ≠ 0 := hnpos.ne'
    have hsec : sectionOnCircle (fun x : ℝ => Real.sin ((n : ℝ) * x)) := by
      refine ⟨ContDiff.sin (contDiff_const.mul contDiff_id), fun x => ?_⟩
      show Real.sin ((n : ℝ) * (x + period)) = Real.sin ((n : ℝ) * x)
      rw [mul_add]
      exact Real.sin_add_nat_mul_two_pi _ n
    have d1 : deriv (fun x : ℝ => Real.sin ((n : ℝ) * x)) =
        fun x => Real.cos ((n : ℝ) * x) * ((n : ℝ) * 1) :=
      funext fun x => (((hasDerivAt_id' x).const_mul (n : ℝ)).sin).deriv
    have d2 : deriv (fun x : ℝ => Real.cos ((n : ℝ) * x) * ((n : ℝ) * 1)) =
        fun x => -Real.sin ((n : ℝ) * x) * ((n : ℝ) * 1) * ((n : ℝ) * 1) :=
      funext fun x => ((((hasDerivAt_id' x).const_mul (n : ℝ)).cos).mul_const ((n : ℝ) * 1)).deriv
    have hP : P (fun x : ℝ => Real.sin ((n : ℝ) * x)) =
        fun x => -Real.sin ((n : ℝ) * x) * ((n : ℝ) * 1) * ((n : ℝ) * 1) := by
      unfold P
      rw [d1, d2]
    have hfun : (fun x : ℝ => (P (fun x : ℝ => Real.sin ((n : ℝ) * x)) x +
          k * Real.sin ((n : ℝ) * x)) * Real.sin ((n : ℝ) * x)) =
        fun x => (k - (n : ℝ) ^ 2) * Real.sin ((n : ℝ) * x) ^ 2 := by
      funext x
      simp only [hP]
      ring
    have hs0 : Real.sin ((n : ℝ) * 0) = 0 := by rw [mul_zero, Real.sin_zero]
    have hs : Real.sin ((n : ℝ) * period) = 0 := by
      have h2 := Real.sin_nat_mul_pi (2 * n)
      have e : ((2 * n : ℕ) : ℝ) * Real.pi = (n : ℝ) * period := by
        unfold period
        push_cast
        ring
      rw [e] at h2
      exact h2
    have hinv : (n : ℝ)⁻¹ * (n : ℝ) = 1 := inv_mul_cancel₀ hc
    have hI : ∫ x in (0 : ℝ)..period, Real.sin ((n : ℝ) * x) ^ 2 = Real.pi := by
      have h1 : ∫ x in (0 : ℝ)..period, Real.sin ((n : ℝ) * x) ^ 2 =
          (n : ℝ)⁻¹ • ∫ x in (n : ℝ) * 0..(n : ℝ) * period, Real.sin x ^ 2 :=
        intervalIntegral.integral_comp_mul_left (f := fun y => Real.sin y ^ 2) hc
      rw [h1, integral_sin_sq, smul_eq_mul, hs0, hs]
      unfold period
      linear_combination Real.pi * hinv
    have hval : pairing (fun x => P (fun x : ℝ => Real.sin ((n : ℝ) * x)) x +
          k * Real.sin ((n : ℝ) * x)) (fun x : ℝ => Real.sin ((n : ℝ) * x)) =
        (k - (n : ℝ) ^ 2) * Real.pi := by
      show ∫ x in (0 : ℝ)..period, (P (fun x : ℝ => Real.sin ((n : ℝ) * x)) x +
          k * Real.sin ((n : ℝ) * x)) * Real.sin ((n : ℝ) * x) = (k - (n : ℝ) ^ 2) * Real.pi
      rw [hfun, intervalIntegral.integral_const_mul, hI]
    have h0 : 0 ≤ (k - (n : ℝ) ^ 2) * Real.pi := le_of_le_of_eq (h _ hsec) hval
    have hn2 : k < (n : ℝ) ^ 2 := by
      nlinarith [mul_nonneg hnpos.le (sub_nonneg.mpr hn1)]
    have hneg : (k - (n : ℝ) ^ 2) * Real.pi < 0 :=
      mul_neg_of_neg_of_pos (by linarith) Real.pi_pos
    linarith
