import OMAStatements.S_mo_365715
import Mathlib

/-!
Iterating the contraction gives d(T^n x, T^n y) ≤ λ^n d(x, y). When s λ < 1, the b-triangle
inequality and induction on n - m give the geometric Cauchy bound. For a general λ < 1 choose k
with s λ^k < 1: the Picard iterates of S = T^k are Cauchy, their limit x* is a fixed point of S
(b-triangle inequality), T x* is another fixed point of S, hence T x* = x*. Uniqueness and the
convergence of T^n x₀ follow from d(T^n x₀, x*) ≤ λ^n d(x₀, x*). The remaining parts are direct.
-/

theorem OMA.solution : type_of% @OMA.S_mo_365715.main := by
  have iterb : ∀ (X : Type) (d : X → X → ℝ) (T : X → X) (lam : ℝ), 0 ≤ lam →
      (∀ x y, d (T x) (T y) ≤ lam * d x y) →
      ∀ (n : ℕ) (x y : X), d (T^[n] x) (T^[n] y) ≤ lam ^ n * d x y := by
    intro X d T lam hlam hT n
    induction n with
    | zero => intro x y; simp
    | succ n ih =>
      intro x y
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', pow_succ]
      calc d (T (T^[n] x)) (T (T^[n] y)) ≤ lam * d (T^[n] x) (T^[n] y) := hT _ _
        _ ≤ lam * (lam ^ n * d x y) := mul_le_mul_of_nonneg_left (ih x y) hlam
        _ = lam ^ n * lam * d x y := by ring
  have small : ∀ r : ℝ, 0 ≤ r → r < 1 → ∀ K : ℝ, 0 ≤ K → ∀ ε > 0,
      ∃ N : ℕ, ∀ n ≥ N, r ^ n * K < ε := by
    intro r hr0 hr1 K hK ε hε
    obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one (show 0 < ε / (K + 1) from div_pos hε (by linarith)) hr1
    refine ⟨N, fun n hn => ?_⟩
    have h1 : r ^ n ≤ r ^ N := pow_le_pow_of_le_one hr0 hr1.le hn
    calc r ^ n * K ≤ r ^ N * K := mul_le_mul_of_nonneg_right h1 hK
      _ ≤ ε / (K + 1) * K := mul_le_mul_of_nonneg_right hN.le hK
      _ < ε := by
        rw [div_mul_eq_mul_div, div_lt_iff₀ (by linarith)]
        linarith
  have P2 : ∀ (X : Type) (d : X → X → ℝ) (s : ℝ), 1 ≤ s → (∀ x y, 0 ≤ d x y) →
      (∀ x, d x x = 0) → (∀ x y z, d x z ≤ s * (d x y + d y z)) →
      ∀ (T : X → X) (lam : ℝ), 0 ≤ lam → s * lam < 1 → (∀ x y, d (T x) (T y) ≤ lam * d x y) →
        (∀ (x₀ : X) (m n : ℕ), m ≤ n →
          d (T^[m] x₀) (T^[n] x₀) ≤ (s * lam ^ m / (1 - s * lam)) * d x₀ (T x₀)) ∧
        (∀ (x₀ xstar : X), T xstar = xstar → ∀ m : ℕ,
          d (T^[m] x₀) xstar ≤ lam ^ m * d x₀ xstar) := by
    intro X d s hs hnn hdd htri T lam hlam hslam hT
    have hc : 0 < 1 - s * lam := by linarith
    have hs0 : 0 ≤ s := by linarith
    refine ⟨fun x₀ m n hmn => ?_, fun x₀ xstar hx m => ?_⟩
    · have step : ∀ k : ℕ, d (T^[k] x₀) (T^[k + 1] x₀) ≤ lam ^ k * d x₀ (T x₀) := by
        intro k
        have h := iterb X d T lam hlam hT k x₀ (T x₀)
        rwa [← Function.iterate_succ_apply] at h
      have hD0 : 0 ≤ d x₀ (T x₀) := hnn _ _
      have main : ∀ j m : ℕ, d (T^[m] x₀) (T^[m + j] x₀) ≤
          s * lam ^ m / (1 - s * lam) * d x₀ (T x₀) := by
        intro j
        induction j with
        | zero =>
          intro m
          rw [Nat.add_zero, hdd]
          exact mul_nonneg (div_nonneg (mul_nonneg hs0 (pow_nonneg hlam m)) hc.le) hD0
        | succ j ih =>
          intro m
          have h1 := step m
          have h2 := ih (m + 1)
          rw [show m + (j + 1) = m + 1 + j by omega]
          calc d (T^[m] x₀) (T^[m + 1 + j] x₀)
              ≤ s * (d (T^[m] x₀) (T^[m + 1] x₀) + d (T^[m + 1] x₀) (T^[m + 1 + j] x₀)) :=
                htri _ _ _
            _ ≤ s * (lam ^ m * d x₀ (T x₀) +
                  s * lam ^ (m + 1) / (1 - s * lam) * d x₀ (T x₀)) :=
                mul_le_mul_of_nonneg_left (add_le_add h1 h2) hs0
            _ = s * lam ^ m / (1 - s * lam) * d x₀ (T x₀) := by
                linear_combination (-(s * lam ^ m * d x₀ (T x₀))) * inv_mul_cancel₀ hc.ne'
      obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hmn
      exact main j m
    · have h := iterb X d T lam hlam hT m x₀ xstar
      rwa [Function.iterate_fixed hx] at h
  refine ⟨?_, P2, ?_, ?_⟩
  · intro X d s hs hnn hz hsym htri hcomp T lam hlam0 hlam1 hT x₀
    have hdd : ∀ x, d x x = 0 := fun x => (hz x x).mpr rfl
    have hs0 : 0 < s := by linarith
    obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one (inv_pos.mpr hs0) hlam1
    have hsμ : s * lam ^ k < 1 := by
      calc s * lam ^ k < s * s⁻¹ := mul_lt_mul_of_pos_left hk hs0
        _ = 1 := mul_inv_cancel₀ hs0.ne'
    have hμ0 : 0 ≤ lam ^ k := pow_nonneg hlam0 k
    have hμ1 : lam ^ k < 1 := by nlinarith [mul_nonneg (sub_nonneg.mpr hs) hμ0]
    have hS : ∀ x y, d (T^[k] x) (T^[k] y) ≤ lam ^ k * d x y := iterb X d T lam hlam0 hT k
    have P := (P2 X d s hs hnn hdd htri (T^[k]) (lam ^ k) hμ0 hsμ hS).1 x₀
    let u : ℕ → X := fun n => (T^[k])^[n] x₀
    have hK : 0 ≤ s / (1 - s * lam ^ k) * d x₀ (T^[k] x₀) :=
      mul_nonneg (div_nonneg hs0.le (by linarith)) (hnn _ _)
    have hcauchy : ∀ ε > 0, ∃ N : ℕ, ∀ m ≥ N, ∀ n ≥ N, d (u m) (u n) < ε := by
      intro ε hε
      obtain ⟨N, hN⟩ := small (lam ^ k) hμ0 hμ1 _ hK ε hε
      refine ⟨N, fun m hm n hn => ?_⟩
      rcases le_total m n with h | h
      · calc d (u m) (u n) ≤ s * (lam ^ k) ^ m / (1 - s * lam ^ k) * d x₀ (T^[k] x₀) :=
              P m n h
          _ = (lam ^ k) ^ m * (s / (1 - s * lam ^ k) * d x₀ (T^[k] x₀)) := by ring
          _ < ε := hN m hm
      · rw [hsym]
        calc d (u n) (u m) ≤ s * (lam ^ k) ^ n / (1 - s * lam ^ k) * d x₀ (T^[k] x₀) :=
              P n m h
          _ = (lam ^ k) ^ n * (s / (1 - s * lam ^ k) * d x₀ (T^[k] x₀)) := by ring
          _ < ε := hN n hn
    obtain ⟨xs, hxs⟩ := hcomp u hcauchy
    have hfixS : T^[k] xs = xs := by
      have hle : ∀ ε > 0, d (T^[k] xs) xs ≤ ε := by
        intro ε hε
        have hε' : 0 < ε / (s * (lam ^ k + 1)) := div_pos hε (mul_pos hs0 (by linarith))
        obtain ⟨N, hN⟩ := hxs _ hε'
        have a := hN N le_rfl
        have b := hN (N + 1) (by omega)
        have hu : T^[k] (u N) = u (N + 1) := (Function.iterate_succ_apply' (T^[k]) N x₀).symm
        calc d (T^[k] xs) xs ≤ s * (d (T^[k] xs) (T^[k] (u N)) + d (T^[k] (u N)) xs) :=
              htri _ _ _
          _ ≤ s * (lam ^ k * d xs (u N) + d (u (N + 1)) xs) :=
              mul_le_mul_of_nonneg_left
                (add_le_add (hS _ _) (le_of_eq (congrArg (fun z => d z xs) hu))) hs0.le
          _ = s * (lam ^ k * d (u N) xs + d (u (N + 1)) xs) := by rw [hsym xs (u N)]
          _ ≤ s * (lam ^ k * (ε / (s * (lam ^ k + 1))) + ε / (s * (lam ^ k + 1))) :=
              mul_le_mul_of_nonneg_left
                (add_le_add (mul_le_mul_of_nonneg_left a.le hμ0) b.le) hs0.le
          _ = ε := by
              linear_combination ε * mul_inv_cancel₀ (show s * (lam ^ k + 1) ≠ 0 by
                have : 0 < s * (lam ^ k + 1) := mul_pos hs0 (by linarith)
                exact this.ne')
      have h0 : d (T^[k] xs) xs ≤ 0 := by
        by_contra h
        rw [not_le] at h
        have := hle _ (half_pos h)
        linarith
      exact (hz _ _).mp (le_antisymm h0 (hnn _ _))
    have hfix : T xs = xs := by
      have h1 : T^[k] (T xs) = T xs := by
        rw [← Function.iterate_succ_apply, Function.iterate_succ_apply', hfixS]
      have h2 : d (T xs) xs ≤ lam ^ k * d (T xs) xs := by
        have h := hS (T xs) xs
        rwa [h1, hfixS] at h
      exact (hz _ _).mp (le_antisymm (by nlinarith [hnn (T xs) xs]) (hnn _ _))
    refine ⟨xs, hfix, fun y hy => ?_, fun ε hε => ?_⟩
    · have h2 : d y xs ≤ lam * d y xs := by
        have h := hT y xs
        rwa [hy, hfix] at h
      exact (hz _ _).mp (le_antisymm (by nlinarith [hnn y xs]) (hnn _ _))
    · obtain ⟨N, hN⟩ := small lam hlam0 hlam1 (d x₀ xs) (hnn _ _) ε hε
      refine ⟨N, fun n hn => ?_⟩
      have h := iterb X d T lam hlam0 hT n x₀ xs
      rw [Function.iterate_fixed hfix] at h
      exact lt_of_le_of_lt h (hN n hn)
  · show (∀ x y : ℝ, 0 ≤ (x - y) ^ 2) ∧ (∀ x y : ℝ, (x - y) ^ 2 = 0 ↔ x = y) ∧
      (∀ x y : ℝ, (x - y) ^ 2 = (y - x) ^ 2) ∧
      (∀ x y z : ℝ, (x - z) ^ 2 ≤ 2 * ((x - y) ^ 2 + (y - z) ^ 2)) ∧
      (∀ s : ℝ, s < 2 → s * ((0 - 1) ^ 2 + (1 - 2) ^ 2) < (0 - 2) ^ 2)
    refine ⟨fun x y => sq_nonneg _, fun x y => ?_, fun x y => by ring, fun x y z => ?_,
      fun s hs => by linarith⟩
    · rw [pow_eq_zero_iff two_ne_zero, sub_eq_zero]
    · nlinarith [sq_nonneg (x - 2 * y + z)]
  · refine ⟨?_, fun x y => by ring, fun x h => by linarith⟩
    intro X d s hs hnn hz hsym htri u x y hx hy
    have hle : ∀ ε > 0, d x y ≤ ε := by
      intro ε hε
      have hε' : 0 < ε / (2 * s) := div_pos hε (by linarith)
      obtain ⟨N1, h1⟩ := hx _ hε'
      obtain ⟨N2, h2⟩ := hy _ hε'
      have a := h1 (max N1 N2) (le_max_left _ _)
      have b := h2 (max N1 N2) (le_max_right _ _)
      calc d x y ≤ s * (d x (u (max N1 N2)) + d (u (max N1 N2)) y) := htri _ _ _
        _ = s * (d (u (max N1 N2)) x + d (u (max N1 N2)) y) := by rw [hsym x]
        _ ≤ s * (ε / (2 * s) + ε / (2 * s)) :=
            mul_le_mul_of_nonneg_left (add_le_add a.le b.le) hs.le
        _ = ε := by
            linear_combination ε * mul_inv_cancel₀ (show (2 * s) ≠ 0 from (mul_pos two_pos hs).ne')
    have h0 : d x y ≤ 0 := by
      by_contra h
      rw [not_le] at h
      have := hle _ (half_pos h)
      linarith
    exact (hz _ _).mp (le_antisymm h0 (hnn _ _))
