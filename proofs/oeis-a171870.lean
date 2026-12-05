import OMAStatements.S_oeis_a171870
import Mathlib

/-!
The Collatz orbit of an odd `n` passes through `3n+1 = 2^h * v` and then halves `h` times down to
the next odd term `v`, so a Collatz hit at `1` yields an odd term equal to `1`; take the least
positive index `p` with this property. The closed formula follows by induction on the recursion of
the numerator, and evaluating at `3` gives `2^T_j * oddTerm n j`, which vanishes after subtracting
`2^T_p` when `oddTerm n p = 1`.
-/

open OMA.S_oeis_a171870 Polynomial in
theorem OMA.solution : type_of% @OMA.S_oeis_a171870.main := by
  intro hC n hn
  have hF2 : ∀ m j, 2 ^ halvings (oddTerm m j) * oddTerm m (j + 1) = 3 * oddTerm m j + 1 :=
    fun m j => Nat.ordProj_mul_ordCompl_eq_self (3 * oddTerm m j + 1) 2
  have hodd : ∀ m j, ¬ 2 ∣ oddTerm m (j + 1) := by
    intro m j
    have := Nat.not_dvd_ordCompl Nat.prime_two (n := 3 * oddTerm m j + 1) (by omega)
    exact this
  have hF1 : ∀ h v i, i ≤ h → collatzStep^[i] (2 ^ h * v) = 2 ^ (h - i) * v := by
    intro h v i
    induction i with
    | zero => intro _; simp
    | succ i ih =>
      intro hi
      rw [Function.iterate_succ_apply', ih (by omega)]
      obtain ⟨k, hk⟩ : ∃ k, h - i = k + 1 := ⟨h - i - 1, by omega⟩
      rw [hk, show h - (i + 1) = k by omega, pow_succ]
      show (if 2 ∣ 2 ^ k * 2 * v then 2 ^ k * 2 * v / 2 else 3 * (2 ^ k * 2 * v) + 1) = _
      rw [if_pos ⟨2 ^ k * v, by ring⟩]
      exact Nat.div_eq_of_eq_mul_left (by norm_num) (by ring)
  have hF4 : ∀ m j, oddTerm m (j + 1) = oddTerm (oddTerm m 1) j := by
    intro m j
    induction j with
    | zero => rfl
    | succ j ih =>
      show (3 * oddTerm m (j + 1) + 1) / 2 ^ halvings (oddTerm m (j + 1)) =
        (3 * oddTerm (oddTerm m 1) j + 1) / 2 ^ halvings (oddTerm (oddTerm m 1) j)
      rw [ih]
  have hF5 : ∀ t m, Odd m → collatzStep^[t] m = 1 → ∃ p, oddTerm m p = 1 := by
    intro t
    induction t using Nat.strong_induction_on with
    | _ t ih =>
      intro m hm ht
      by_cases h1 : m = 1
      · exact ⟨0, h1⟩
      have hm2 : ¬ 2 ∣ m := by rw [Nat.odd_iff] at hm; omega
      have hv : 2 ^ halvings m * oddTerm m 1 = 3 * m + 1 := hF2 m 0
      have hstep : collatzStep m = 2 ^ halvings m * oddTerm m 1 := by
        rw [hv]; exact if_neg hm2
      obtain _ | s := t
      · exact (h1 ht).elim
      rw [Function.iterate_succ_apply, hstep] at ht
      by_cases hs : s < halvings m
      · rw [hF1 _ _ _ hs.le] at ht
        have hd : 2 ∣ 2 ^ (halvings m - s) * oddTerm m 1 :=
          dvd_mul_of_dvd_left (dvd_pow_self 2 (by omega)) _
        rw [ht] at hd
        exact absurd (Nat.le_of_dvd one_pos hd) (by norm_num)
      · rw [show s = (s - halvings m) + halvings m by omega, Function.iterate_add_apply,
          hF1 _ _ _ le_rfl, Nat.sub_self, pow_zero, one_mul] at ht
        have h1odd : ¬ 2 ∣ oddTerm m 1 := hodd m 0
        obtain ⟨p', hp'⟩ := ih (s - halvings m) (by omega) (oddTerm m 1)
          (Nat.odd_iff.mpr (by omega)) ht
        exact ⟨p' + 1, (hF4 m p').trans hp'⟩
  obtain ⟨t, ht⟩ := hC n hn.pos
  have hex : ∃ p, 0 < p ∧ oddTerm n p = 1 := by
    obtain ⟨p₀, hp₀⟩ := hF5 t n hn ht
    rcases Nat.eq_zero_or_pos p₀ with h0 | h0
    · subst h0
      have hn1 : n = 1 := hp₀
      subst hn1
      refine ⟨1, one_pos, ?_⟩
      show (3 * 1 + 1) / 2 ^ ((3 * 1 + 1).factorization 2) = 1
      rw [show 3 * 1 + 1 = 2 ^ 2 by norm_num, Nat.factorization_pow_self Nat.prime_two,
        Nat.div_self (by norm_num)]
    · exact ⟨p₀, h0, hp₀⟩
  have hform : ∀ p, numerator n p = C (n : ℤ) * X ^ p +
      ∑ j ∈ Finset.range p, C ((2 : ℤ) ^ totalHalvings n j) * X ^ (p - 1 - j) := by
    intro p
    induction p with
    | zero =>
      show C (n : ℤ) = C (n : ℤ) * X ^ 0 +
        ∑ j ∈ Finset.range 0, C ((2 : ℤ) ^ totalHalvings n j) * X ^ (0 - 1 - j)
      simp
    | succ p ih =>
      show X * numerator n p + C ((2 : ℤ) ^ totalHalvings n p) = _
      rw [ih, Finset.sum_range_succ, mul_add, Finset.mul_sum]
      have hs : ∑ j ∈ Finset.range p, X * (C ((2 : ℤ) ^ totalHalvings n j) * X ^ (p - 1 - j)) =
          ∑ j ∈ Finset.range p, C ((2 : ℤ) ^ totalHalvings n j) * X ^ (p + 1 - 1 - j) := by
        refine Finset.sum_congr rfl (fun j hj => ?_)
        rw [Finset.mem_range] at hj
        rw [show p + 1 - 1 - j = (p - 1 - j) + 1 by omega, pow_succ]
        ring
      rw [hs, show p + 1 - 1 - p = 0 by omega, pow_zero, mul_one, pow_succ]
      ring
  have hev : ∀ j, (numerator n j).eval 3 = 2 ^ (totalHalvings n j) * (oddTerm n j : ℤ) := by
    intro j
    induction j with
    | zero =>
      show eval 3 (C (n : ℤ)) = 2 ^ (∑ i ∈ Finset.range 0, halvings (oddTerm n i)) * (n : ℤ)
      simp
    | succ j ih =>
      have hT : totalHalvings n (j + 1) = totalHalvings n j + halvings (oddTerm n j) :=
        Finset.sum_range_succ _ _
      have keyZ : (2 : ℤ) ^ halvings (oddTerm n j) * (oddTerm n (j + 1) : ℤ) =
          3 * (oddTerm n j : ℤ) + 1 := by exact_mod_cast hF2 n j
      show eval 3 (X * numerator n j + C ((2 : ℤ) ^ totalHalvings n j)) = _
      rw [eval_add, eval_mul, eval_X, eval_C, ih, hT, pow_add, mul_assoc, keyZ]
      ring
  refine ⟨Nat.find hex, (Nat.find_spec hex).1, (Nat.find_spec hex).2,
    fun j hj hjp hj1 => Nat.find_min hex hjp ⟨hj, hj1⟩, ?_, ?_⟩
  · show numerator n _ - C _ = _
    rw [hform]
  · rw [Polynomial.dvd_iff_isRoot]
    show eval 3 (numerator n _ - C _) = 0
    rw [eval_sub, hev, eval_C, (Nat.find_spec hex).2]
    simp
