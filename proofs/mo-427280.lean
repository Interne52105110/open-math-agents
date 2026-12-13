import OMAStatements.S_mo_427280
import Mathlib

/-!
Use the defining inequalities for the ceiling after clearing the
positive denominator. The ceiling rises exactly at multiples.
Summation telescopes, and a multiple translates the ceiling.
-/

theorem OMA.solution : type_of% @OMA.S_mo_427280.main := by
  intro f
  have bounds (d : ℕ) (n : ℤ) (hd : 1 ≤ d) (k : ℤ) :
      ⌈(n : ℚ) / d⌉ = k ↔ (k - 1) * d < n ∧ n ≤ k * d := by
    have h : (0 : ℚ) < d := by positivity
    rw [Int.ceil_eq_iff, lt_div_iff₀ h, div_le_iff₀ h]
    norm_cast
  have step (d : ℕ) (n : ℤ) (hd : 1 ≤ d) :
      2 * ⌈((n + 1 : ℤ) : ℚ) / d⌉ - f d n = 2 * ⌈(n : ℚ) / d⌉ := by
    let k := ⌈(n : ℚ) / d⌉
    have hk := (bounds d n hd k).mp rfl
    dsimp [f]
    by_cases h : (d : ℤ) ∣ n
    · rw [if_pos h]
      obtain ⟨a, ha⟩ := h
      have hpos : (0 : ℤ) < d := by omega
      have hka : k = a := by
        apply (bounds d n hd a).mpr
        rw [ha]
        constructor <;> nlinarith
      have hnext := (bounds d (n+1) hd (a+1)).mpr (by rw [ha]; constructor <;> nlinarith)
      rw [hnext]
      change _ = 2 * k
      omega
    · rw [if_neg h]
      have hn : n ≠ k * d := fun he => h ⟨k, he.trans (mul_comm _ _)⟩
      rw [(bounds d (n+1) hd k).mpr (by omega)]
      exact sub_zero _
  refine ⟨step, ?_, ?_, ?_⟩
  · intro d n hd
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ, ih]
      have h := step d n hd
      push_cast at h ⊢
      omega
  · intro d n hd hn
    have h := step d n (by omega)
    simp only [f, if_neg hn] at h
    omega
  · intro d m k n hd hm
    have he : (m : ℤ) = (m / d : ℕ) * (d : ℤ) := by
      exact_mod_cast (Nat.div_mul_cancel hm).symm
    rw [sub_eq_iff_eq_add]
    apply (bounds d _ hd _).mpr
    have h := (bounds d n hd ⌈(n : ℚ) / d⌉).mp rfl
    rw [he]
    constructor <;> linarith
