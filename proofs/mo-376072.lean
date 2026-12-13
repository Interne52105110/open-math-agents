import OMAStatements.S_mo_376072
import Mathlib

/-!
Bézout makes the parameter difference integral. For increasing lengths use pairs with second coordinate one and choose the sign to make the mixed term nonnegative.
-/

open OMA.S_mo_376072 in
theorem OMA.solution : type_of% @OMA.S_mo_376072.main := by
  constructor
  · intro p q hg x y hx hx' hy hy' ht
    obtain ⟨⟨m, hm⟩, n, hn⟩ := ht
    dsimp at hm hn
    have h := Int.gcd_eq_gcd_ab p q
    rw [hg] at h
    have he : (1 : ℝ) = p * (Int.gcdA p q : ℝ) + q * (Int.gcdB p q : ℝ) := by
      exact_mod_cast h
    let z := m * Int.gcdA p q + n * Int.gcdB p q
    have hz : x - y = (z : ℝ) := by
      unfold z
      push_cast
      rw [← hm, ← hn]
      linear_combination (x - y) * he
    have hl : (-1 : ℤ) < z := by exact_mod_cast (show (-1 : ℝ) < z by linarith)
    have hu : z < 1 := by exact_mod_cast (show (z : ℝ) < 1 by linarith)
    rw [show z = 0 by omega, Int.cast_zero] at hz
    exact sub_eq_zero.mp hz
  · intro a b c ha hd
    have hc : 0 < c := pos_of_mul_pos_right (show 0 < a * c by nlinarith) ha.le
    have aux (s : ℤ) (hs : (s : ℝ) ^ 2 = 1) (hb : 0 ≤ b * (s : ℝ)) :
        ∃ seq : ℕ → ℤ × ℤ, (∀ k, Int.gcd (seq k).1 (seq k).2 = 1) ∧
          (∀ k, 0 < geoLen a b c (seq k).1 (seq k).2) ∧
          ∀ k, geoLen a b c (seq k).1 (seq k).2 <
            geoLen a b c (seq (k + 1)).1 (seq (k + 1)).2 := by
      have eq (k : ℕ) : geoLen a b c (s * k) 1 =
          Real.sqrt (a * (k : ℝ)^2 + 2 * (b * s) * k + c) := by
        simp [geoLen, mul_pow, hs, mul_assoc]
      refine ⟨fun k => (s * k, 1), fun k => by simp, ?_, ?_⟩
      · intro k
        rw [eq]
        exact Real.sqrt_pos.2 (by positivity)
      · intro k
        rw [eq, eq]
        apply Real.sqrt_lt_sqrt (by positivity)
        push_cast
        nlinarith [mul_nonneg ha.le (Nat.cast_nonneg (α := ℝ) k)]
    rcases le_total 0 b with h | h
    · exact aux 1 (by norm_num) (by simpa)
    · exact aux (-1) (by norm_num) (by simpa)
