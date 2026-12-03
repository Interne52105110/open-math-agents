import OMAStatements.S_mo_485192
import Mathlib

/-!
Each part is elementary. The weight exp (2 a |k|) changes by at most a factor exp (2 a) under the
shift k to k + 1 or k - 1, since |k| and |k + 1| differ by at most 1. Multiplying by q ^ k or q ^ (-k)
costs at most a factor exp (2 (-log q) |k|), which is absorbed by raising a to a - log q. Density
comes from cutting a square-summable sequence to a finite set outside of which its tail is small,
and the weight exp (-c |k|) is summable on the integers by comparison with two geometric series.
-/

open OMA.S_mo_485192 in
theorem OMA.solution : type_of% @OMA.S_mo_485192.main := by
  intro q hq0 hq1
  have hL : Real.log q < 0 := Real.log_neg hq0 hq1
  have hqC : (q : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hq0.ne'
  have hnorm : ∀ k : ℤ, ‖(q : ℂ) ^ k‖ = q ^ k := by
    intro k
    rw [norm_zpow, Complex.norm_real, Real.norm_of_nonneg hq0.le]
  have hpow : ∀ m : ℤ, (q ^ m) ^ 2 = Real.exp (2 * Real.log q * (m : ℝ)) := by
    intro m
    rw [← Real.rpow_intCast, Real.rpow_def_of_pos hq0, sq, ← Real.exp_add]
    congr 1
    ring
  -- shift bounds
  have hshift : ∀ (f : ℤ → ℂ) (d : ℤ), (d = 1 ∨ d = -1) → f ∈ U → ∀ a : ℝ, 0 < a →
      Summable (fun k : ℤ => ‖f (k + d)‖ ^ 2 * Real.exp (2 * a * |(k : ℝ)|)) ∧
      (∑' k : ℤ, ‖f (k + d)‖ ^ 2 * Real.exp (2 * a * |(k : ℝ)|)) ≤
        Real.exp (2 * a) * (∑' k : ℤ, ‖f k‖ ^ 2 * Real.exp (2 * a * |(k : ℝ)|)) := by
    intro f d hd hf a ha
    have hf' : ∀ a : ℝ, 0 < a →
        Summable (fun k : ℤ => ‖f k‖ ^ 2 * Real.exp (2 * a * |(k : ℝ)|)) := hf
    have hle : ∀ k : ℤ, ‖f (k + d)‖ ^ 2 * Real.exp (2 * a * |(k : ℝ)|) ≤
        Real.exp (2 * a) * (‖f (k + d)‖ ^ 2 * Real.exp (2 * a * |((k + d : ℤ) : ℝ)|)) := by
      intro k
      have hw : Real.exp (2 * a * |(k : ℝ)|) ≤
          Real.exp (2 * a) * Real.exp (2 * a * |((k + d : ℤ) : ℝ)|) := by
        rw [← Real.exp_add, Real.exp_le_exp]
        have h3 := abs_sub_abs_le_abs_sub (k : ℝ) ((k + d : ℤ) : ℝ)
        have h4 : |(k : ℝ) - ((k + d : ℤ) : ℝ)| = 1 := by
          rcases hd with h | h <;> subst h <;> push_cast <;> simp
        nlinarith
      have h0 : 0 ≤ ‖f (k + d)‖ ^ 2 := by positivity
      nlinarith [mul_le_mul_of_nonneg_left hw h0]
    let g : ℤ → ℝ := fun k => ‖f k‖ ^ 2 * Real.exp (2 * a * |(k : ℝ)|)
    have hs : Summable (fun k : ℤ => Real.exp (2 * a) *
        (‖f (k + d)‖ ^ 2 * Real.exp (2 * a * |((k + d : ℤ) : ℝ)|))) :=
      ((Equiv.addRight d).summable_iff.mpr (hf' a ha)).mul_left _
    have ht : ∑' k : ℤ, (‖f (k + d)‖ ^ 2 * Real.exp (2 * a * |((k + d : ℤ) : ℝ)|)) =
        ∑' k : ℤ, ‖f k‖ ^ 2 * Real.exp (2 * a * |(k : ℝ)|) :=
      (Equiv.addRight d).tsum_eq g
    have hsl : Summable (fun k : ℤ => ‖f (k + d)‖ ^ 2 * Real.exp (2 * a * |(k : ℝ)|)) :=
      Summable.of_nonneg_of_le (fun k => by positivity) hle hs
    refine ⟨hsl, ?_⟩
    calc (∑' k : ℤ, ‖f (k + d)‖ ^ 2 * Real.exp (2 * a * |(k : ℝ)|))
        ≤ ∑' k : ℤ, Real.exp (2 * a) *
            (‖f (k + d)‖ ^ 2 * Real.exp (2 * a * |((k + d : ℤ) : ℝ)|)) :=
          Summable.tsum_le_tsum hle hsl hs
      _ = _ := by rw [tsum_mul_left, ht]
  -- multiplier bounds
  have hmult : ∀ (f : ℤ → ℂ) (e : ℤ → ℤ), (∀ k : ℤ, |((e k : ℤ) : ℝ)| = |(k : ℝ)|) →
      f ∈ U → ∀ a : ℝ, 0 < a →
      Summable (fun k : ℤ => ‖(q : ℂ) ^ (e k) * f k‖ ^ 2 * Real.exp (2 * a * |(k : ℝ)|)) ∧
      (∑' k : ℤ, ‖(q : ℂ) ^ (e k) * f k‖ ^ 2 * Real.exp (2 * a * |(k : ℝ)|)) ≤
        (∑' k : ℤ, ‖f k‖ ^ 2 * Real.exp (2 * (a + (-Real.log q)) * |(k : ℝ)|)) := by
    intro f e he hf a ha
    have hf' : ∀ a : ℝ, 0 < a →
        Summable (fun k : ℤ => ‖f k‖ ^ 2 * Real.exp (2 * a * |(k : ℝ)|)) := hf
    have hle : ∀ k : ℤ, ‖(q : ℂ) ^ (e k) * f k‖ ^ 2 * Real.exp (2 * a * |(k : ℝ)|) ≤
        ‖f k‖ ^ 2 * Real.exp (2 * (a + (-Real.log q)) * |(k : ℝ)|) := by
      intro k
      rw [norm_mul, hnorm, mul_pow, hpow]
      have h1 : Real.exp (2 * Real.log q * ((e k : ℤ) : ℝ)) ≤
          Real.exp (2 * (-Real.log q) * |(k : ℝ)|) := by
        rw [Real.exp_le_exp, ← he k]
        nlinarith [neg_abs_le ((e k : ℤ) : ℝ)]
      have h2 : Real.exp (2 * (a + (-Real.log q)) * |(k : ℝ)|) =
          Real.exp (2 * (-Real.log q) * |(k : ℝ)|) * Real.exp (2 * a * |(k : ℝ)|) := by
        rw [← Real.exp_add]
        congr 1
        ring
      rw [h2]
      have h0 : 0 ≤ ‖f k‖ ^ 2 * Real.exp (2 * a * |(k : ℝ)|) := by positivity
      nlinarith [mul_le_mul_of_nonneg_right h1 h0]
    have hs := hf' (a + (-Real.log q)) (by linarith)
    have hsl : Summable
        (fun k : ℤ => ‖(q : ℂ) ^ (e k) * f k‖ ^ 2 * Real.exp (2 * a * |(k : ℝ)|)) :=
      Summable.of_nonneg_of_le (fun k => by positivity) hle hs
    exact ⟨hsl, Summable.tsum_le_tsum hle hsl hs⟩
  have hid : ∀ k : ℤ, |(((fun m : ℤ => m) k : ℤ) : ℝ)| = |(k : ℝ)| := fun k => rfl
  have hneg : ∀ k : ℤ, |(((fun m : ℤ => -m) k : ℤ) : ℝ)| = |(k : ℝ)| := by
    intro k
    push_cast
    exact abs_neg _
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- part 1
    show ∀ a : ℝ, 0 < a → _
    intro a _
    simp
  · -- part 2
    intro f g hf hg
    have hf' : ∀ a : ℝ, 0 < a →
        Summable (fun k : ℤ => ‖f k‖ ^ 2 * Real.exp (2 * a * |(k : ℝ)|)) := hf
    have hg' : ∀ a : ℝ, 0 < a →
        Summable (fun k : ℤ => ‖g k‖ ^ 2 * Real.exp (2 * a * |(k : ℝ)|)) := hg
    show ∀ a : ℝ, 0 < a → _
    intro a ha
    refine Summable.of_nonneg_of_le (fun k => by positivity) (fun k => ?_)
      (((hf' a ha).mul_left 2).add ((hg' a ha).mul_left 2))
    show ‖f k + g k‖ ^ 2 * _ ≤ _
    have h1 : ‖f k + g k‖ ^ 2 ≤ 2 * ‖f k‖ ^ 2 + 2 * ‖g k‖ ^ 2 := by
      have h := pow_le_pow_left₀ (norm_nonneg _) (norm_add_le (f k) (g k)) 2
      nlinarith [sq_nonneg (‖f k‖ - ‖g k‖)]
    have h0 : 0 ≤ Real.exp (2 * a * |(k : ℝ)|) := (Real.exp_pos _).le
    nlinarith [mul_le_mul_of_nonneg_right h1 h0]
  · -- part 3
    intro c f hf
    have hf' : ∀ a : ℝ, 0 < a →
        Summable (fun k : ℤ => ‖f k‖ ^ 2 * Real.exp (2 * a * |(k : ℝ)|)) := hf
    show ∀ a : ℝ, 0 < a → _
    intro a ha
    refine ((hf' a ha).mul_left (‖c‖ ^ 2)).congr (fun k => ?_)
    rw [Pi.smul_apply, smul_eq_mul, norm_mul, mul_pow]
    ring
  · -- part 4
    intro f hf ε hε
    classical
    have ht := tendsto_tsum_compl_atTop_zero (fun k : ℤ => ‖f k‖ ^ 2)
    obtain ⟨s, hs⟩ := (ht.eventually (gt_mem_nhds (by positivity : (0 : ℝ) < ε ^ 2))).exists
    have e : (fun k : ℤ => ‖f k - (if k ∈ s then f k else 0)‖ ^ 2) =
        ((↑s : Set ℤ)ᶜ).indicator (fun k : ℤ => ‖f k‖ ^ 2) := by
      funext k
      by_cases hk : k ∈ s <;> simp [hk]
    refine ⟨fun k => if k ∈ s then f k else 0, ?_, ?_, ?_⟩
    · show ∀ a : ℝ, 0 < a → _
      intro a _
      apply summable_of_ne_finset_zero (s := s)
      intro b hb
      simp [hb]
    · show Summable (fun k : ℤ => ‖f k - (if k ∈ s then f k else 0)‖ ^ 2)
      rw [e]
      exact hf.indicator _
    · show (∑' k : ℤ, ‖f k - (if k ∈ s then f k else 0)‖ ^ 2) < ε ^ 2
      rw [e, ← tsum_subtype]
      exact hs
  · -- part 5
    exact fun f hf a ha => hf a ha
  · -- part 6
    intro a b _ hab
    have hc : 0 < 2 * (b - a) := by linarith
    have hr0 : 0 ≤ Real.exp (-(2 * (b - a))) := (Real.exp_pos _).le
    have hr1 : Real.exp (-(2 * (b - a))) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
    have hg := summable_geometric_of_lt_one hr0 hr1
    refine Summable.of_nat_of_neg (hg.congr (fun n => ?_)) (hg.congr (fun n => ?_))
    · rw [← Real.exp_nat_mul]
      congr 1
      simp only [Int.cast_natCast, Nat.abs_cast]
      ring
    · rw [← Real.exp_nat_mul]
      congr 1
      simp only [Int.cast_neg, Int.cast_natCast, abs_neg, Nat.abs_cast]
      ring
  · -- part 7
    intro f hf
    show ∀ a : ℝ, 0 < a → _
    intro a ha
    exact (hshift f 1 (Or.inl rfl) hf a ha).1
  · -- part 8
    intro f hf
    show ∀ a : ℝ, 0 < a → _
    intro a ha
    exact (hshift f (-1) (Or.inr rfl) hf a ha).1
  · -- part 9
    intro f hf
    show ∀ a : ℝ, 0 < a → _
    intro a ha
    exact (hmult f (fun m => m) hid hf a ha).1
  · -- part 10
    intro f hf
    show ∀ a : ℝ, 0 < a → _
    intro a ha
    exact (hmult f (fun m => -m) hneg hf a ha).1
  · -- part 11
    intro f hf a ha
    exact (hshift f 1 (Or.inl rfl) hf a ha).2
  · -- part 12
    intro f hf a ha
    exact (hshift f (-1) (Or.inr rfl) hf a ha).2
  · -- part 13
    intro f hf a ha
    exact (hmult f (fun m => m) hid hf a ha).2
  · -- part 14
    intro f hf a ha
    exact (hmult f (fun m => -m) hneg hf a ha).2
  · -- part 15
    intro f _
    funext k
    show (q : ℂ) ^ (k + 1) * f (k + 1) = (q : ℂ) * ((q : ℂ) ^ k * f (k + 1))
    rw [zpow_add_one₀ hqC]
    ring
