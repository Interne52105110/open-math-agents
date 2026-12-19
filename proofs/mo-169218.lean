import OMAStatements.S_mo_169218
import Mathlib

/-!
Bound the smallest denominators, clear denominators to get an equation in `ℕ`, and enumerate.

* Three terms: `a ≥ 2`, `3 / a ≥ 1` gives `a ≤ 3`, and `2 / b ≥ 1 / 2` gives `b ≤ 4`; then
  `bc + ac + ab = abc` determines `c`. The solutions are `(2,3,6)`, `(2,4,4)`, `(3,3,3)`.
* Four terms: `2 ≤ a ≤ 4`, `3 ≤ b ≤ 6`, `c ≤ 12`, and `d` is determined by
  `bcd + acd + abd + abc = abcd`. There are fourteen solutions.
-/

open OMA.S_mo_169218 in
theorem OMA.solution : type_of% @OMA.S_mo_169218.main := by
  have hinv : ∀ x : ℕ, 0 < x → (x : ℚ) * (x : ℚ)⁻¹ = 1 := fun x hx =>
    mul_inv_cancel₀ (by exact_mod_cast hx.ne')
  have hle : ∀ x y : ℕ, 0 < x → x ≤ y → (1 : ℚ) / y ≤ 1 / x := fun x y hx h =>
    one_div_le_one_div_of_le (by exact_mod_cast hx) (by exact_mod_cast h)
  have hpos : ∀ x : ℕ, 0 < x → (0 : ℚ) < 1 / x := fun x hx => by
    have : (0 : ℚ) < x := by exact_mod_cast hx
    positivity
  have hS3 : S3 = ↑({(2, 3, 6), (2, 4, 4), (3, 3, 3)} : Finset (ℕ × ℕ × ℕ)) := by
    ext ⟨a, b, c⟩
    simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff, Prod.mk.injEq]
    constructor
    · rintro ⟨ha, hab, hbc, h⟩
      have ha' : 0 < a := ha
      have hab' : a ≤ b := hab
      have hbc' : b ≤ c := hbc
      have h' : (1 : ℚ) / a + 1 / b + 1 / c = 1 := h
      have hb : 0 < b := lt_of_lt_of_le ha' hab'
      have hc : 0 < c := lt_of_lt_of_le hb hbc'
      have i1 := hle a b ha' hab'
      have i2 := hle b c hb hbc'
      have p1 := hpos b hb
      have p2 := hpos c hc
      have ha2 : 2 ≤ a := by
        by_contra hcon
        have h1 : a = 1 := by omega
        rw [h1, Nat.cast_one, div_one] at h'
        linarith
      have ha3 : a ≤ 3 := by
        by_contra hcon
        have h4 : (4 : ℚ) ≤ a := by exact_mod_cast (by omega : 4 ≤ a)
        have h5 : (1 : ℚ) / a ≤ 1 / 4 := one_div_le_one_div_of_le (by norm_num) h4
        linarith
      have hb4 : b ≤ 4 := by
        by_contra hcon
        have h4 : (5 : ℚ) ≤ b := by exact_mod_cast (by omega : 5 ≤ b)
        have h5 : (1 : ℚ) / b ≤ 1 / 5 := one_div_le_one_div_of_le (by norm_num) h4
        have h6 : (1 : ℚ) / a ≤ 1 / 2 :=
          one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast ha2)
        linarith
      have hQ : (b : ℚ) * c + a * c + a * b = a * b * c := by
        linear_combination ((a : ℚ) * b * c) * h' - ((b : ℚ) * c) * hinv a ha'
          - ((a : ℚ) * c) * hinv b hb - ((a : ℚ) * b) * hinv c hc
      have hN : b * c + a * c + a * b = a * b * c := by exact_mod_cast hQ
      interval_cases a <;> interval_cases b <;> simp <;> omega
    · rintro (⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩) <;>
        exact ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩
  have hS4 : S4 = ↑({(2, 3, 7, 42), (2, 3, 8, 24), (2, 3, 9, 18), (2, 3, 10, 15), (2, 3, 12, 12),
      (2, 4, 5, 20), (2, 4, 6, 12), (2, 4, 8, 8), (2, 5, 5, 10), (2, 6, 6, 6), (3, 3, 4, 12),
      (3, 3, 6, 6), (3, 4, 4, 6), (4, 4, 4, 4)} : Finset (ℕ × ℕ × ℕ × ℕ)) := by
    ext ⟨a, b, c, d⟩
    simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff, Prod.mk.injEq]
    constructor
    · rintro ⟨ha, hab, hbc, hcd, h⟩
      have ha' : 0 < a := ha
      have hab' : a ≤ b := hab
      have hbc' : b ≤ c := hbc
      have hcd' : c ≤ d := hcd
      have h' : (1 : ℚ) / a + 1 / b + 1 / c + 1 / d = 1 := h
      have hb : 0 < b := lt_of_lt_of_le ha' hab'
      have hc : 0 < c := lt_of_lt_of_le hb hbc'
      have hd : 0 < d := lt_of_lt_of_le hc hcd'
      have i1 := hle a b ha' hab'
      have i2 := hle b c hb hbc'
      have i3 := hle c d hc hcd'
      have p1 := hpos b hb
      have p2 := hpos c hc
      have p3 := hpos d hd
      have ha2 : 2 ≤ a := by
        by_contra hcon
        have h1 : a = 1 := by omega
        rw [h1, Nat.cast_one, div_one] at h'
        linarith
      have ha4 : a ≤ 4 := by
        by_contra hcon
        have h4 : (5 : ℚ) ≤ a := by exact_mod_cast (by omega : 5 ≤ a)
        have h5 : (1 : ℚ) / a ≤ 1 / 5 := one_div_le_one_div_of_le (by norm_num) h4
        linarith
      have hA : (1 : ℚ) / a ≤ 1 / 2 :=
        one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast ha2)
      have hb3 : 3 ≤ b := by
        by_contra hcon
        have hA2 : (1 : ℚ) / 2 ≤ 1 / a :=
          one_div_le_one_div_of_le (by exact_mod_cast ha') (by exact_mod_cast (by omega : a ≤ 2))
        have hB2 : (1 : ℚ) / 2 ≤ 1 / b :=
          one_div_le_one_div_of_le (by exact_mod_cast hb) (by exact_mod_cast (by omega : b ≤ 2))
        linarith
      have hb6 : b ≤ 6 := by
        by_contra hcon
        have h4 : (7 : ℚ) ≤ b := by exact_mod_cast (by omega : 7 ≤ b)
        have h5 : (1 : ℚ) / b ≤ 1 / 7 := one_div_le_one_div_of_le (by norm_num) h4
        linarith
      have hB : (1 : ℚ) / b ≤ 1 / 3 :=
        one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast hb3)
      have hc12 : c ≤ 12 := by
        by_contra hcon
        have h4 : (13 : ℚ) ≤ c := by exact_mod_cast (by omega : 13 ≤ c)
        have h5 : (1 : ℚ) / c ≤ 1 / 13 := one_div_le_one_div_of_le (by norm_num) h4
        linarith
      have hQ : (b : ℚ) * c * d + a * c * d + a * b * d + a * b * c = a * b * c * d := by
        linear_combination ((a : ℚ) * b * c * d) * h' - ((b : ℚ) * c * d) * hinv a ha'
          - ((a : ℚ) * c * d) * hinv b hb - ((a : ℚ) * b * d) * hinv c hc
          - ((a : ℚ) * b * c) * hinv d hd
      have hN : b * c * d + a * c * d + a * b * d + a * b * c = a * b * c * d := by
        exact_mod_cast hQ
      interval_cases a <;> interval_cases b <;> interval_cases c <;> simp <;> omega
    · rintro (⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ |
        ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ |
        ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ |
        ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩) <;>
        exact ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  refine ⟨?_, ?_⟩
  · rw [hS3, Set.ncard_coe_finset]
    decide
  · rw [hS4, Set.ncard_coe_finset]
    decide
