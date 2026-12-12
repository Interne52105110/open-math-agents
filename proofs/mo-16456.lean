import OMAStatements.S_mo_16456
import Mathlib

/-!
Let `P 0 = 1`, `P (m+1) = 2 X P m - (P m)'` (Rodrigues recurrence).  By induction
`(P (m+1))' = 2 (m+1) P m`, hence `P` satisfies the three-term recurrence and `H_m = P m`.
This gives the derivative identity and the values at `0`.  For the generating function, the
`m`-th complex derivative of `exp(-w^2)` is `(-1)^m P_m(w) exp(-w^2)`, so the Taylor series of the
entire function `exp(-w^2)` at `x`, evaluated at `x - z`, is the claimed series.
The norms of `critTerm` at `x = 0` are computed from the values `H_m(0)`, and the remaining
statements are comparisons with `sum 1/(n+1)^2` and with the harmonic series.
-/

open OMA.S_mo_16456 in
theorem OMA.solution : type_of% @OMA.S_mo_16456.main := by
  have hrec : ∀ (m : ℕ) (x : ℝ), hermitePoly (m + 2) x =
      2 * x * hermitePoly (m + 1) x - 2 * ((m + 1 : ℕ) : ℝ) * hermitePoly m x := fun _ _ => rfl
  have h0 : ∀ x : ℝ, hermitePoly 0 x = 1 := fun _ => rfl
  have h1 : ∀ x : ℝ, hermitePoly 1 x = 2 * x := fun _ => rfl
  obtain ⟨P, hP0, hPs⟩ : ∃ P : ℕ → Polynomial ℝ, P 0 = 1 ∧
      ∀ m, P (m + 1) = Polynomial.C 2 * Polynomial.X * P m - Polynomial.derivative (P m) :=
    ⟨fun m => Nat.rec (motive := fun _ => Polynomial ℝ) 1
      (fun _ p => Polynomial.C 2 * Polynomial.X * p - Polynomial.derivative p) m,
      rfl, fun _ => rfl⟩
  have e1P : P 1 = Polynomial.C 2 * Polynomial.X := by
    rw [hPs 0, hP0, Polynomial.derivative_one, sub_zero, mul_one]
  have hPd : ∀ m : ℕ, Polynomial.derivative (P (m + 1)) =
      Polynomial.C (2 * ((m + 1 : ℕ) : ℝ)) * P m := by
    intro m
    induction m with
    | zero =>
      show Polynomial.derivative (P 1) = Polynomial.C (2 * ((1 : ℕ) : ℝ)) * P 0
      rw [e1P, hP0, Polynomial.derivative_C_mul, Polynomial.derivative_X, Nat.cast_one,
        mul_one, mul_one, mul_one]
    | succ m ih =>
      have hd : Polynomial.derivative (P m) =
          Polynomial.C 2 * Polynomial.X * P m - P (m + 1) := by
        rw [hPs m]
        ring
      have hcc : (2 * ((m + 1 + 1 : ℕ) : ℝ)) = 2 + 2 * ((m + 1 : ℕ) : ℝ) := by
        push_cast
        ring
      have d1 : Polynomial.derivative (Polynomial.C 2 * Polynomial.X * P (m + 1)) =
          Polynomial.C 2 * P (m + 1) +
            Polynomial.C 2 * Polynomial.X * (Polynomial.C (2 * ((m + 1 : ℕ) : ℝ)) * P m) := by
        rw [Polynomial.derivative_mul, Polynomial.derivative_C_mul, Polynomial.derivative_X,
          mul_one, ih]
      have d2 : Polynomial.derivative (Polynomial.C (2 * ((m + 1 : ℕ) : ℝ)) * P m) =
          Polynomial.C (2 * ((m + 1 : ℕ) : ℝ)) *
            (Polynomial.C 2 * Polynomial.X * P m - P (m + 1)) := by
        rw [Polynomial.derivative_C_mul, hd]
      rw [hPs (m + 1), ih, Polynomial.derivative_sub, d1, d2, hcc, Polynomial.C_add]
      ring
  have h3t : ∀ m : ℕ, P (m + 2) = Polynomial.C 2 * Polynomial.X * P (m + 1) -
      Polynomial.C (2 * ((m + 1 : ℕ) : ℝ)) * P m := by
    intro m
    rw [hPs (m + 1), hPd m]
  have hHP : ∀ (x : ℝ) (m : ℕ), hermitePoly m x = (P m).eval x ∧
      hermitePoly (m + 1) x = (P (m + 1)).eval x := by
    intro x m
    induction m with
    | zero =>
      refine ⟨?_, ?_⟩
      · rw [h0, hP0, Polynomial.eval_one]
      · show hermitePoly 1 x = (P 1).eval x
        rw [h1, e1P, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
    | succ m ih =>
      refine ⟨ih.2, ?_⟩
      show hermitePoly (m + 2) x = (P (m + 2)).eval x
      rw [hrec, h3t, ih.1, ih.2, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_mul,
        Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_C, Polynomial.eval_X]
  have hHP' : ∀ (m : ℕ) (x : ℝ), hermitePoly m x = (P m).eval x := fun m x => (hHP x m).1
  -- part 1
  have part1 : ∀ (m : ℕ) (x : ℝ),
      HasDerivAt (hermitePoly (m + 1)) (2 * ((m + 1 : ℕ) : ℝ) * hermitePoly m x) x ∧
      4 * ((m + 2 : ℕ) : ℝ) * ((m + 1 : ℕ) : ℝ) * hermitePoly m x -
        2 * x * (2 * ((m + 2 : ℕ) : ℝ) * hermitePoly (m + 1) x) +
        2 * ((m + 2 : ℕ) : ℝ) * hermitePoly (m + 2) x = 0 := by
    intro m x
    refine ⟨?_, ?_⟩
    · have hfun : hermitePoly (m + 1) = fun y => (P (m + 1)).eval y := funext (hHP' (m + 1))
      have hd := (P (m + 1)).hasDerivAt x
      rw [hPd m, Polynomial.eval_mul, Polynomial.eval_C, ← hHP' m x] at hd
      rw [hfun]
      exact hd
    · rw [hrec]
      ring
  -- part 2
  have part2 : ∀ k : ℕ, hermitePoly (2 * k + 1) 0 = 0 ∧
      hermitePoly (2 * k) 0 =
        (-1 : ℝ) ^ k * ((Nat.factorial (2 * k) : ℝ) / (Nat.factorial k : ℝ)) := by
    intro k
    induction k with
    | zero =>
      refine ⟨?_, ?_⟩
      · show hermitePoly 1 0 = 0
        rw [h1, mul_zero]
      · show hermitePoly 0 0 = _
        rw [h0]
        simp
    | succ k ih =>
      obtain ⟨ih1, ih2⟩ := ih
      have a1 : hermitePoly (2 * k + 2) 0 =
          -(2 * ((2 * k + 1 : ℕ) : ℝ)) * hermitePoly (2 * k) 0 := by
        rw [hrec, ih1]
        ring
      have a2 : hermitePoly (2 * k + 3) 0 = 0 := by
        rw [hrec, ih1]
        ring
      have hK : (Nat.factorial k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
      have hk1 : (k : ℝ) + 1 ≠ 0 := by positivity
      have hkf : (Nat.factorial (k + 1) : ℝ) = ((k : ℝ) + 1) * (Nat.factorial k : ℝ) := by
        exact_mod_cast Nat.factorial_succ k
      have h2f : (Nat.factorial (2 * k + 2) : ℝ) =
          (2 * (k : ℝ) + 2) * ((2 * (k : ℝ) + 1) * (Nat.factorial (2 * k) : ℝ)) := by
        have a : Nat.factorial (2 * k + 2) =
            (2 * k + 2) * ((2 * k + 1) * Nat.factorial (2 * k)) := by
          rw [show 2 * k + 2 = (2 * k + 1) + 1 from rfl, Nat.factorial_succ, Nat.factorial_succ]
        exact_mod_cast a
      have hfrac : (2 * (k : ℝ) + 2) * ((2 * (k : ℝ) + 1) * (Nat.factorial (2 * k) : ℝ)) /
            (((k : ℝ) + 1) * (Nat.factorial k : ℝ)) =
          (2 * (2 * (k : ℝ) + 1) * (Nat.factorial (2 * k) : ℝ)) / (Nat.factorial k : ℝ) := by
        rw [div_eq_div_iff (mul_ne_zero hk1 hK) hK]
        ring
      refine ⟨a2, ?_⟩
      show hermitePoly (2 * k + 2) 0 =
        (-1 : ℝ) ^ (k + 1) * ((Nat.factorial (2 * k + 2) : ℝ) / (Nat.factorial (k + 1) : ℝ))
      rw [a1, ih2, h2f, hkf, hfrac, pow_succ]
      push_cast
      ring
  -- the complex side
  obtain ⟨Pc, hPc⟩ : ∃ Pc : ℕ → Polynomial ℂ, ∀ m, Pc m = (P m).map Complex.ofRealHom :=
    ⟨fun m => (P m).map Complex.ofRealHom, fun _ => rfl⟩
  have hPc0 : Pc 0 = 1 := by rw [hPc, hP0, Polynomial.map_one]
  have hPcs : ∀ m : ℕ, Pc (m + 1) =
      Polynomial.C 2 * Polynomial.X * Pc m - Polynomial.derivative (Pc m) := by
    intro m
    rw [hPc, hPc, hPs, Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_mul,
      Polynomial.map_C, Polynomial.map_X, Polynomial.derivative_map, map_ofNat]
  have hPcx : ∀ (m : ℕ) (x : ℝ), (Pc m).eval (x : ℂ) = ((hermitePoly m x : ℝ) : ℂ) := by
    intro m x
    rw [hPc, Polynomial.eval_map, hHP' m x]
    exact Polynomial.eval₂_at_apply Complex.ofRealHom x
  have hT : ∀ m : ℕ, iteratedDeriv m (fun w : ℂ => Complex.exp (-(w * w))) =
      fun w : ℂ => (-1 : ℂ) ^ m * ((Pc m).eval w * Complex.exp (-(w * w))) := by
    intro m
    induction m with
    | zero =>
      rw [iteratedDeriv_zero]
      funext w
      rw [hPc0, Polynomial.eval_one, pow_zero, one_mul, one_mul]
    | succ m ih =>
      rw [iteratedDeriv_succ, ih]
      funext w
      apply HasDerivAt.deriv
      have k1 : HasDerivAt (fun w : ℂ => (Pc m).eval w)
          ((Polynomial.derivative (Pc m)).eval w) w := (Pc m).hasDerivAt w
      have k2 : HasDerivAt (fun w : ℂ => Complex.exp (-(w * w)))
          (Complex.exp (-(w * w)) * -(1 * w + w * 1)) w :=
        ((hasDerivAt_id w).mul (hasDerivAt_id w)).neg.cexp
      have k3 : HasDerivAt
          (fun w : ℂ => (-1 : ℂ) ^ m * ((Pc m).eval w * Complex.exp (-(w * w))))
          ((-1 : ℂ) ^ m * ((Polynomial.derivative (Pc m)).eval w * Complex.exp (-(w * w)) +
            (Pc m).eval w * (Complex.exp (-(w * w)) * -(1 * w + w * 1)))) w :=
        (k1.mul k2).const_mul _
      have e : (-1 : ℂ) ^ (m + 1) * ((Pc (m + 1)).eval w * Complex.exp (-(w * w))) =
          (-1 : ℂ) ^ m * ((Polynomial.derivative (Pc m)).eval w * Complex.exp (-(w * w)) +
            (Pc m).eval w * (Complex.exp (-(w * w)) * -(1 * w + w * 1))) := by
        rw [hPcs, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_mul,
          Polynomial.eval_C, Polynomial.eval_X, pow_succ]
        ring
      rw [e]
      exact k3
  have hfd : Differentiable ℂ (fun w : ℂ => Complex.exp (-(w * w))) :=
    (differentiable_id.mul differentiable_id).neg.cexp
  have key : ∀ (x : ℝ) (z : ℂ),
      HasSum (fun m : ℕ => (z ^ m / (Nat.factorial m : ℂ)) * (hermitePoly m x : ℂ))
        (Complex.exp (2 * (x : ℂ) * z - z ^ 2)) := by
    intro x z
    have hsum := (Complex.hasSum_taylorSeries_of_entire hfd (x : ℂ) ((x : ℂ) - z)).mul_left
      (Complex.exp ((x : ℂ) * x))
    have hs : ∀ m : ℕ, ((-1 : ℂ) ^ m) * ((-1) ^ m) = 1 := fun m => by
      rw [← mul_pow, neg_one_mul, neg_neg, one_pow]
    have hE : Complex.exp ((x : ℂ) * x) * Complex.exp (-((x : ℂ) * x)) = 1 := by
      rw [← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
    have e1 : (fun m : ℕ => Complex.exp ((x : ℂ) * x) *
          ((Nat.factorial m : ℂ)⁻¹ • (((x : ℂ) - z - x) ^ m •
            iteratedDeriv m (fun w : ℂ => Complex.exp (-(w * w))) (x : ℂ)))) =
        fun m : ℕ => (z ^ m / (Nat.factorial m : ℂ)) * (hermitePoly m x : ℂ) := by
      funext m
      rw [smul_eq_mul, smul_eq_mul,
        show iteratedDeriv m (fun w : ℂ => Complex.exp (-(w * w))) (x : ℂ) =
          (-1 : ℂ) ^ m * ((Pc m).eval (x : ℂ) * Complex.exp (-((x : ℂ) * x))) from
          congrFun (hT m) x,
        sub_sub_cancel_left, neg_pow, hPcx]
      linear_combination ((Nat.factorial m : ℂ)⁻¹ * z ^ m * (hermitePoly m x : ℂ) *
          Complex.exp ((x : ℂ) * x) * Complex.exp (-((x : ℂ) * x))) * hs m +
        ((Nat.factorial m : ℂ)⁻¹ * z ^ m * (hermitePoly m x : ℂ)) * hE
    have e2 : Complex.exp ((x : ℂ) * x) * Complex.exp (-(((x : ℂ) - z) * ((x : ℂ) - z))) =
        Complex.exp (2 * (x : ℂ) * z - z ^ 2) := by
      rw [← Complex.exp_add]
      congr 1
      ring
    have h2 : HasSum (fun m : ℕ => Complex.exp ((x : ℂ) * x) *
          ((Nat.factorial m : ℂ)⁻¹ • (((x : ℂ) - z - x) ^ m •
            iteratedDeriv m (fun w : ℂ => Complex.exp (-(w * w))) (x : ℂ))))
        (Complex.exp ((x : ℂ) * x) * Complex.exp (-(((x : ℂ) - z) * ((x : ℂ) - z)))) := hsum
    rw [e1, e2] at h2
    exact h2
  -- auxiliary facts on logarithms and norms
  have hLn : ∀ n : ℕ, 0 ≤ Real.log ((n : ℝ) + 1) := fun n =>
    Real.log_nonneg (le_add_of_nonneg_left (Nat.cast_nonneg n))
  have hexpL : ∀ n : ℕ, Real.exp (Real.log ((n : ℝ) + 1)) = (n : ℝ) + 1 := fun n =>
    Real.exp_log (by positivity)
  have hnorm : ∀ (r L : ℝ) (m : ℕ), 0 ≤ L →
      ‖((Real.exp r : ℝ) : ℂ) * (-Complex.I * (L : ℂ) / 2) ^ m‖ = Real.exp r * (L / 2) ^ m := by
    intro r L m hL
    rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos r).le, norm_div,
      norm_mul, norm_neg, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_of_nonneg hL,
      Complex.norm_two]
  have hexps : ∀ y : ℝ, HasSum (fun k : ℕ => y ^ k / (Nat.factorial k : ℝ)) (Real.exp y) := by
    intro y
    rw [Real.exp_eq_exp_ℝ]
    exact NormedSpace.expSeries_div_hasSum_exp y
  have hsq2 : Summable (fun n : ℕ => (((n + 1 : ℕ) : ℝ) ^ 2)⁻¹) :=
    (summable_nat_add_iff (f := fun n : ℕ => ((n : ℝ) ^ 2)⁻¹) 1).mpr
      (Real.summable_nat_pow_inv.mpr one_lt_two)
  -- part 5a
  have p5a : ∀ (σ : ℝ) (n : ℕ), HasSum (fun m : ℕ => ‖critTerm σ 0 n m‖)
      (Real.exp (-(σ * Real.log (n + 1 : ℝ)))) := by
    intro σ n
    have he : HasSum (fun k : ℕ => ‖critTerm σ 0 n (2 * k)‖)
        (Real.exp (-(σ * Real.log (n + 1 : ℝ)))) := by
      have hs := (hexps (Real.log (n + 1 : ℝ) ^ 2 / 4)).mul_left
        (Real.exp (-(σ * Real.log (n + 1 : ℝ)) - Real.log (n + 1 : ℝ) ^ 2 / 4))
      have e1 : (fun k : ℕ => ‖critTerm σ 0 n (2 * k)‖) = fun k : ℕ =>
          Real.exp (-(σ * Real.log (n + 1 : ℝ)) - Real.log (n + 1 : ℝ) ^ 2 / 4) *
            ((Real.log (n + 1 : ℝ) ^ 2 / 4) ^ k / (Nat.factorial k : ℝ)) := by
        funext k
        have hF2 : (Nat.factorial (2 * k) : ℝ) ≠ 0 :=
          Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (2 * k))
        have hq : (Real.log (n + 1 : ℝ) / 2) ^ 2 = Real.log (n + 1 : ℝ) ^ 2 / 4 := by ring
        unfold critTerm
        rw [norm_mul, hnorm _ _ _ (hLn n), Complex.norm_real, Real.norm_eq_abs, (part2 k).2,
          abs_div, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, abs_div, Nat.abs_cast,
          Nat.abs_cast, pow_mul, hq, div_right_comm, div_self hF2]
        ring
      have e2 : Real.exp (-(σ * Real.log (n + 1 : ℝ)) - Real.log (n + 1 : ℝ) ^ 2 / 4) *
          Real.exp (Real.log (n + 1 : ℝ) ^ 2 / 4) = Real.exp (-(σ * Real.log (n + 1 : ℝ))) := by
        rw [← Real.exp_add]
        congr 1
        ring
      rw [e1, ← e2]
      exact hs
    have ho : HasSum (fun k : ℕ => ‖critTerm σ 0 n (2 * k + 1)‖) 0 := by
      have e : (fun k : ℕ => ‖critTerm σ 0 n (2 * k + 1)‖) = fun _ => 0 := by
        funext k
        unfold critTerm
        rw [(part2 k).1, zero_div, Complex.ofReal_zero, mul_zero, norm_zero]
      rw [e]
      exact hasSum_zero
    have hsum := HasSum.even_add_odd (f := fun m : ℕ => ‖critTerm σ 0 n m‖) he ho
    rw [add_zero] at hsum
    exact hsum
  have hfun : ∀ σ : ℝ, (fun n : ℕ => ∑' m : ℕ, ‖critTerm σ 0 n m‖) =
      fun n : ℕ => Real.exp (-(σ * Real.log ((n : ℝ) + 1))) :=
    fun σ => funext fun n => (p5a σ n).tsum_eq
  refine ⟨part1, part2, ⟨key, ?_⟩, ?_, ⟨p5a, ?_, ?_⟩, ?_⟩
  · -- part 3b
    intro σ x n
    have h := (key x (-Complex.I * (Real.log (n + 1 : ℝ) : ℂ) / 2)).mul_left
      ((Real.exp (-(σ * Real.log (n + 1 : ℝ)) - Real.log (n + 1 : ℝ) ^ 2 / 4) : ℝ) : ℂ)
    have e1 : (fun m : ℕ =>
          ((Real.exp (-(σ * Real.log (n + 1 : ℝ)) - Real.log (n + 1 : ℝ) ^ 2 / 4) : ℝ) : ℂ) *
            ((-Complex.I * (Real.log (n + 1 : ℝ) : ℂ) / 2) ^ m / (Nat.factorial m : ℂ) *
              (hermitePoly m x : ℂ))) = fun m : ℕ => critTerm σ x n m := by
      funext m
      unfold critTerm
      rw [Complex.ofReal_div, Complex.ofReal_natCast]
      ring
    have e2 : ((Real.exp (-(σ * Real.log (n + 1 : ℝ)) - Real.log (n + 1 : ℝ) ^ 2 / 4) : ℝ) : ℂ) *
          Complex.exp (2 * (x : ℂ) * (-Complex.I * (Real.log (n + 1 : ℝ) : ℂ) / 2) -
            (-Complex.I * (Real.log (n + 1 : ℝ) : ℂ) / 2) ^ 2) =
        Complex.exp (-(σ : ℂ) * (Real.log (n + 1 : ℝ) : ℂ) -
          Complex.I * (x : ℂ) * (Real.log (n + 1 : ℝ) : ℂ)) := by
      rw [Complex.ofReal_exp, ← Complex.exp_add]
      congr 1
      push_cast
      linear_combination (-(Real.log (n + 1 : ℝ) : ℂ) ^ 2 / 4) * Complex.I_sq
    have h2 : HasSum (fun m : ℕ =>
          ((Real.exp (-(σ * Real.log (n + 1 : ℝ)) - Real.log (n + 1 : ℝ) ^ 2 / 4) : ℝ) : ℂ) *
            ((-Complex.I * (Real.log (n + 1 : ℝ) : ℂ) / 2) ^ m / (Nat.factorial m : ℂ) *
              (hermitePoly m x : ℂ)))
        (((Real.exp (-(σ * Real.log (n + 1 : ℝ)) - Real.log (n + 1 : ℝ) ^ 2 / 4) : ℝ) : ℂ) *
          Complex.exp (2 * (x : ℂ) * (-Complex.I * (Real.log (n + 1 : ℝ) : ℂ) / 2) -
            (-Complex.I * (Real.log (n + 1 : ℝ) : ℂ) / 2) ^ 2)) := h
    rw [e1, e2] at h2
    exact h2
  · -- part 4
    intro σ m hσ
    have hbound : ∀ n : ℕ,
        ‖((Real.exp (-(σ * Real.log (n + 1 : ℝ)) - (Real.log (n + 1 : ℝ)) ^ 2 / 4) : ℝ) : ℂ) *
          (((-Complex.I * (Real.log (n + 1 : ℝ) : ℂ)) / 2) ^ m)‖ ≤
        (Nat.factorial m : ℝ) * Real.exp (25 / 4) * (((n + 1 : ℕ) : ℝ) ^ 2)⁻¹ := by
      intro n
      rw [hnorm _ _ m (hLn n)]
      have hL0 := hLn n
      have hE := hexpL n
      generalize Real.log ((n : ℝ) + 1) = L at hL0 hE ⊢
      have hpow : (L / 2) ^ m ≤ Real.exp (L / 2) * (Nat.factorial m : ℝ) :=
        (div_le_iff₀ (Nat.cast_pos.mpr (Nat.factorial_pos m))).mp
          (Real.pow_div_factorial_le_exp (x := L / 2) (by linarith) m)
      have hexp : -(σ * L) - L ^ 2 / 4 + L / 2 ≤ 25 / 4 - 2 * L := by
        nlinarith [mul_nonneg hσ hL0, sq_nonneg (L - 5)]
      have hE2 : Real.exp (2 * L) = ((n : ℝ) + 1) ^ 2 := by
        rw [two_mul, Real.exp_add, hE, sq]
      calc Real.exp (-(σ * L) - L ^ 2 / 4) * (L / 2) ^ m
          ≤ Real.exp (-(σ * L) - L ^ 2 / 4) * (Real.exp (L / 2) * (Nat.factorial m : ℝ)) :=
            mul_le_mul_of_nonneg_left hpow (Real.exp_pos _).le
        _ = Real.exp (-(σ * L) - L ^ 2 / 4 + L / 2) * (Nat.factorial m : ℝ) := by
            rw [Real.exp_add]
            ring
        _ ≤ Real.exp (25 / 4 - 2 * L) * (Nat.factorial m : ℝ) :=
            mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hexp) (Nat.cast_nonneg _)
        _ = (Nat.factorial m : ℝ) * Real.exp (25 / 4) * (((n + 1 : ℕ) : ℝ) ^ 2)⁻¹ := by
            rw [Real.exp_sub, hE2, Nat.cast_add_one]
            ring
    exact Summable.of_nonneg_of_le (fun n => norm_nonneg _) hbound (hsq2.mul_left _)
  · -- part 5b
    intro hs
    rw [hfun] at hs
    have hcmp : Summable (fun n : ℕ => (((n + 1 : ℕ) : ℝ))⁻¹) := by
      refine Summable.of_nonneg_of_le (fun n => by positivity) (fun n => ?_) hs
      have e : ((n : ℝ) + 1)⁻¹ = Real.exp (-Real.log ((n : ℝ) + 1)) := by
        rw [Real.exp_neg, hexpL n]
      rw [Nat.cast_add_one, e]
      exact Real.exp_le_exp.mpr (by linarith [hLn n])
    exact Real.not_summable_natCast_inv
      ((summable_nat_add_iff (f := fun n : ℕ => ((n : ℝ))⁻¹) 1).mp hcmp)
  · -- part 5c
    intro σ hσ
    rw [hfun]
    refine Summable.of_nonneg_of_le (fun n => (Real.exp_pos _).le) (fun n => ?_) hsq2
    have e : (((n : ℝ) + 1) ^ 2)⁻¹ = Real.exp (-(2 * Real.log ((n : ℝ) + 1))) := by
      rw [Real.exp_neg, two_mul, Real.exp_add, hexpL n, sq]
    rw [Nat.cast_add_one, e]
    exact Real.exp_le_exp.mpr (by nlinarith [mul_nonneg (sub_nonneg.mpr hσ) (hLn n)])
  · -- part 6
    intro d
    refine ⟨⌈Real.exp (4 * (d : ℝ))⌉₊, fun k hk => ?_⟩
    have hkr : Real.exp (4 * (d : ℝ)) < (k : ℝ) + 1 := by
      have a1 : Real.exp (4 * (d : ℝ)) ≤ (⌈Real.exp (4 * (d : ℝ))⌉₊ : ℝ) := Nat.le_ceil _
      have a2 : ((⌈Real.exp (4 * (d : ℝ))⌉₊ : ℕ) : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr hk
      linarith
    have hpos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    have hL4 : 4 * (d : ℝ) < Real.log ((k : ℝ) + 1) := (Real.lt_log_iff_exp_lt hpos).mpr hkr
    have hLp : 0 < Real.log ((k : ℝ) + 1) := lt_of_le_of_lt (by positivity) hL4
    have hE := hexpL k
    generalize Real.log ((k : ℝ) + 1) = L at hL4 hLp hE ⊢
    rw [← hE, ← Real.exp_nat_mul]
    exact Real.exp_lt_exp.mpr (by nlinarith [mul_pos hLp (sub_pos.mpr hL4)])
