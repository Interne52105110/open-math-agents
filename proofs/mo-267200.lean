import OMAStatements.S_mo_267200
import Mathlib

/-!
Use the variable y = 1 / √n. The derivative of y raised to 1 + 2it
has constant norm. The resulting difference estimate makes the Abel
remainder plus a boundary allowance decrease at every step.
-/

theorem OMA.solution : type_of% @OMA.S_mo_267200.main := by
  intro χ M t N hM hχ hS
  let z : ℂ := 1 + 2 * Complex.I * t
  let C := 1 + 2 * |t|
  have hc : 1 ≤ C := by unfold C; linarith [abs_nonneg t]
  have hz : z.re = 1 := by simp [z]
  have hn : z ≠ 0 := by intro h; rw [h] at hz; simp at hz
  have hnorm : ‖z‖ ≤ C := by
    refine (norm_add_le (1 : ℂ) (2 * Complex.I * t)).trans ?_
    simp [C]
  let u (n : ℕ) := (Real.sqrt (n : ℝ))⁻¹
  let w (n : ℕ) := (n : ℂ) ^ (-(1 / 2 : ℂ) - Complex.I * (t : ℂ))
  have hw (n : ℕ) : w n = (u n : ℂ) ^ z := by
    have hu : u n = (n : ℝ) ^ (-(1 / 2 : ℝ)) := by
      rw [Real.rpow_neg (by positivity : (0 : ℝ) ≤ n), ← Real.sqrt_eq_rpow]
    rw [hu, ← Complex.cpow_mul_ofReal_nonneg (Nat.cast_nonneg n)]
    unfold w z
    push_cast
    congr 1
    ring
  have hpos (n : ℕ) : 0 < u (n+1) := by unfold u; positivity
  have wn (n : ℕ) : ‖w (n+1)‖ = u (n+1) := by
    rw [hw, Complex.norm_cpow_eq_rpow_re_of_pos (hpos n), hz, Real.rpow_one]
  have diff (n : ℕ) : ‖w (n+1) - w (n+2)‖ ≤ C * (u (n+1) - u (n+2)) := by
    have he : u (n+2) ≤ u (n+1) :=
      (inv_anti₀ (by positivity : 0 < Real.sqrt ((n+1 : ℕ) : ℝ))
        (Real.sqrt_le_sqrt (by push_cast; linarith : ((n+1 : ℕ) : ℝ) ≤ ((n+2 : ℕ) : ℝ))))
    rw [hw, hw]
    apply norm_image_sub_le_of_norm_deriv_le_segment'
      (f := fun x : ℝ => (x : ℂ) ^ z)
      (f' := fun x : ℝ => z * (x : ℂ) ^ (z - 1))
      (a := u (n+2)) (b := u (n+1)) _ _ _ (Set.right_mem_Icc.mpr he)
    · intro x hx
      exact (hasDerivAt_ofReal_cpow_const ((hpos (n+1)).trans_le hx.1).ne' hn).hasDerivWithinAt
    · intro x hx
      rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos ((hpos (n+1)).trans_le hx.1),
        Complex.sub_re, hz, Complex.one_re, sub_self, Real.rpow_zero, mul_one]
      exact hnorm
  let S (n : ℕ) := ∑ i ∈ Finset.Icc 1 n, χ i
  let T (n : ℕ) := ∑ i ∈ Finset.Icc 1 n, χ i * w i
  have step (f : ℕ → ℂ) (n : ℕ) :
      ∑ i ∈ Finset.Icc 1 (n+1), f i = (∑ i ∈ Finset.Icc 1 n, f i) + f (n+1) := by
    have e : Finset.Icc 1 (n+1) = insert (n+1) (Finset.Icc 1 n) := by
      ext i
      simp only [Finset.mem_insert, Finset.mem_Icc]
      omega
    rw [e, Finset.sum_insert (by simp), add_comm]
  have ts (n : ℕ) : T (n+1) = T n + χ (n+1) * w (n+1) := step _ n
  have trivialBound (k : ℕ) : ‖T k‖ ≤ 2 * Real.sqrt k := by
    induction k with
    | zero => simp [T]
    | succ k ih =>
      rw [ts]
      refine (norm_add_le _ _).trans ((add_le_add ih (show ‖χ (k+1) * w (k+1)‖ ≤ u (k+1) from ?_)).trans ?_)
      · rw [norm_mul, wn]
        exact mul_le_of_le_one_left (hpos k).le (hχ _)
      · unfold u
        have hp : 0 < Real.sqrt ((k+1 : ℕ) : ℝ) := by positivity
        rw [← le_sub_iff_add_le', inv_le_iff_one_le_mul₀ hp]
        push_cast
        nlinarith [Real.sq_sqrt (Nat.cast_nonneg (α := ℝ) k),
          Real.sq_sqrt (by positivity : 0 ≤ (k : ℝ) + 1),
          sq_nonneg (Real.sqrt ((k : ℝ) + 1) - Real.sqrt k)]
  let A := M * C
  have ma : M ≤ A := le_mul_of_one_le_right hM hc
  have ap := hM.trans ma
  let P (k : ℕ) := ‖T k - S k * w (k+1)‖ + A * u (k+1)
  have anti : Antitone P := by
    apply antitone_nat_of_succ_le
    intro k
    have ss : S (k+1) = S k + χ (k+1) := step _ k
    have eq : T (k+1) - S (k+1) * w (k+2) =
        T k - S k * w (k+1) + S (k+1) * (w (k+1) - w (k+2)) := by
      rw [ts, ss]
      ring
    have b : ‖S (k+1) * (w (k+1) - w (k+2))‖ ≤ A * (u (k+1) - u (k+2)) := by
      rw [norm_mul, show A = M * C from rfl, mul_assoc]
      exact mul_le_mul (hS _) (diff k) (norm_nonneg _) hM
    unfold P
    rw [eq]
    linarith only [b, norm_add_le (T k - S k * w (k+1)) (S (k+1) * (w (k+1) - w (k+2)))]
  have bd (k : ℕ) : ‖S k * w (k+1)‖ ≤ A * u (k+1) := by
    rw [norm_mul, wn]
    exact mul_le_mul_of_nonneg_right ((hS k).trans ma) (hpos k).le
  have lower : ‖T N‖ ≤ P N := by
    calc
      _ = ‖T N - S N * w (N+1) + S N * w (N+1)‖ := by rw [sub_add_cancel]
      _ ≤ _ := (norm_add_le _ _).trans (add_le_add le_rfl (bd N))
  refine le_min (trivialBound N) (le_min (lower.trans ((anti (Nat.zero_le N)).trans ?_)) ?_)
  · change P 0 ≤ A
    simp [P, S, T, u]
  change ‖T N‖ ≤ 4 * Real.sqrt A
  let k := ⌊A⌋₊
  have hk : (k : ℝ) ≤ A := Nat.floor_le ap
  have sq := Real.sqrt_le_sqrt hk
  by_cases h : k ≤ N
  · have aux : A * u (k+1) ≤ Real.sqrt A := by
      unfold u
      rw [← div_eq_mul_inv, div_le_iff₀ (by positivity)]
      have lt : A < ((k+1 : ℕ) : ℝ) := by push_cast; exact Nat.lt_floor_add_one A
      exact (Real.mul_self_sqrt ap).symm.le.trans
        (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt lt.le) (Real.sqrt_nonneg _))
    apply (lower.trans (anti h)).trans
    unfold P
    linarith only [norm_sub_le (T k) (S k * w (k+1)), bd k, trivialBound k, sq, aux]
  · have le : (N : ℝ) ≤ k := by exact_mod_cast (lt_of_not_ge h).le
    linarith only [trivialBound N, Real.sqrt_le_sqrt le, sq, Real.sqrt_nonneg A]
