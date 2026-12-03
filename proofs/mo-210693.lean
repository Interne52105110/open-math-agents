import OMAStatements.S_mo_210693
import Mathlib

/-!
The statement is false. Take one player with one coordinate, payoff `-t^4/4` and gradient `-t^3`.
All hypotheses hold (concave payoff, strictly monotone gradient, unique equilibrium 0), but for any
fixed step `δ`, the gradient iteration `t ↦ t - δ t^3` started at `a = 3/δ + 1` grows at least
linearly (`|y k| ≥ a (k+1)`), so it is not eventually bounded.
-/

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_210693.main) := by
  intro hmain
  refine absurd (hmain 1 (fun _ => 1) (fun _ => Set.univ) (fun _ x => -(x 0 0) ^ 4 / 4)
    (fun x _ _ => -(x 0 0) ^ 3) (fun _ => 1) 0 (fun _ => one_pos) ?_ ?_ ?_ ?_ ?_) ?_
  · intro x i
    obtain rfl := Subsingleton.elim i 0
    refine ⟨convex_univ, fun a _ b _ p q hp hq hpq => ?_⟩
    have hc := (Even.convexOn_pow (by decide : Even 4)).2 (Set.mem_univ (a 0))
      (Set.mem_univ (b 0)) hp hq hpq
    simp only [smul_eq_mul, Function.update_self, Pi.add_apply, Pi.smul_apply] at hc ⊢
    linarith
  · intro x i j
    obtain rfl := Subsingleton.elim i 0
    obtain rfl := Subsingleton.elim j 0
    simp only [Function.update_self]
    have h4 := ((hasDerivAt_pow 4 (x 0 0)).neg).div_const 4
    have e : ((4 : ℕ) : ℝ) * x 0 0 ^ (4 - 1) = 4 * x 0 0 ^ 3 := by norm_num
    exact h4.congr_deriv (by rw [e]; ring)
  · intro x y _ _ hxy
    simp only [Fin.sum_univ_one, one_mul]
    have hne : x 0 0 ≠ y 0 0 := by
      intro h
      apply hxy
      funext i j
      obtain rfl := Subsingleton.elim i 0
      obtain rfl := Subsingleton.elim j 0
      exact h
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · have h3 := Odd.strictMono_pow (by decide : Odd 3) hlt
      exact mul_neg_of_neg_of_pos (by linarith) (by linarith)
    · have h3 := Odd.strictMono_pow (by decide : Odd 3) hlt
      exact mul_neg_of_pos_of_neg (by linarith) (by linarith)
  · unfold OMA.S_mo_210693.Nash
    refine ⟨fun _ => Set.mem_univ _, fun i t _ => ?_⟩
    obtain rfl := Subsingleton.elim i 0
    simp only [Function.update_self, Pi.zero_apply]
    nlinarith [sq_nonneg ((t 0) ^ 2)]
  · intro x hx
    unfold OMA.S_mo_210693.Nash at hx
    have h0 := hx.2 0 0 (Set.mem_univ _)
    simp only [Function.update_self, Pi.zero_apply] at h0
    have hpos : (0 : ℝ) ≤ x 0 0 ^ 4 := by positivity
    have h4 : x 0 0 ^ 4 = 0 := by linarith
    have hx0 : x 0 0 = 0 := pow_eq_zero_iff (by norm_num) |>.1 h4
    funext i j
    obtain rfl := Subsingleton.elim i 0
    obtain rfl := Subsingleton.elim j 0
    exact hx0
  · rintro ⟨δ, hδ, H⟩
    obtain ⟨a, ha1, hda⟩ : ∃ a : ℝ, 1 ≤ a ∧ 3 ≤ δ * a := by
      refine ⟨3 / δ + 1, ?_, ?_⟩
      · have : 0 < 3 / δ := by positivity
        linarith
      · rw [mul_add, mul_div_cancel₀ 3 hδ.ne']
        linarith
    obtain ⟨y, hy0, hys⟩ : ∃ y : ℕ → ℝ, y 0 = a ∧ ∀ k, y (k + 1) = y k - δ * y k ^ 3 :=
      ⟨fun k => Nat.rec (motive := fun _ => ℝ) a (fun _ t => t - δ * t ^ 3) k, rfl, fun _ => rfl⟩
    have hg : ∀ k : ℕ, a * ((k : ℝ) + 1) ≤ |y k| := by
      intro k
      induction k with
      | zero =>
        rw [hy0, abs_of_pos (by linarith : (0 : ℝ) < a)]
        norm_num
      | succ k ih =>
        have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
        have hyk : a ≤ |y k| := by nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ a) hk]
        have hsq : a ^ 2 ≤ y k ^ 2 := by
          rw [← sq_abs (y k)]
          exact pow_le_pow_left₀ (by linarith) hyk 2
        have h3 : 3 ≤ δ * y k ^ 2 := by
          nlinarith [mul_le_mul_of_nonneg_left hsq hδ.le,
            mul_le_mul_of_nonneg_right hda (by linarith : (0 : ℝ) ≤ a)]
        have hbig : 2 ≤ |1 - δ * y k ^ 2| := by
          rw [abs_sub_comm]
          have := le_abs_self (δ * y k ^ 2 - 1)
          linarith
        rw [hys, show y k - δ * y k ^ 3 = y k * (1 - δ * y k ^ 2) by ring, abs_mul]
        push_cast
        nlinarith [mul_le_mul_of_nonneg_left hbig (abs_nonneg (y k))]
    obtain ⟨C, N, hC⟩ := H δ hδ le_rfl (fun k _ _ => y k) (fun _ _ => Set.mem_univ _)
      (fun k _ _ => by simp only [hys]; ring)
    have hk := hC (N + ⌈C⌉₊) (Nat.le_add_right _ _)
    simp only [sub_zero] at hk
    have h1 := (norm_le_pi_norm _ (0 : Fin 1)).trans hk
    have h2 := (norm_le_pi_norm _ (0 : Fin 1)).trans h1
    simp only [Real.norm_eq_abs] at h2
    have hK := hg (N + ⌈C⌉₊)
    have hc := Nat.le_ceil C
    have hN : (0 : ℝ) ≤ N := Nat.cast_nonneg N
    push_cast at hK
    nlinarith [mul_le_mul_of_nonneg_right ha1
      (by positivity : (0 : ℝ) ≤ (N : ℝ) + ⌈C⌉₊ + 1)]
