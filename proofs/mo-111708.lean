import OMAStatements.S_mo_111708
import Mathlib

/-!
Explicit linear algebra. Solving `grad = 0` step by step gives `x = 0` for `E_8` over any
ring and, for `E_7`, forces `x = (0,0,0,-t,0,t,t)` with `2 t = 0`, on which `q = t^2`.
Positive definiteness over `ℤ` comes from explicit sums of squares
(`24 q_{E_7}` and `120 q_{E_8}`). Points: `(1,0,1,0,…)` when `2 = 0` and `(1,0,i,0,…)`
when `i^2 = -1`. For binary forms, `4ac - b^2 ≡ 0, 3 (mod 4)` and `(1 - b, 2a)` is a zero.
-/

open OMA.S_mo_111708 in
theorem OMA.solution : type_of% @OMA.S_mo_111708.main := by
  have gen7 : ∀ (R : Type) [CommRing R] (x : Fin 7 → R), (∀ i, gradE7 x i = 0) →
      x 0 = 0 ∧ x 1 = 0 ∧ x 2 = 0 ∧ x 4 = 0 ∧ x 3 = -x 6 ∧ x 5 = x 6 ∧ 2 * x 6 = 0 := by
    intro R _ x hg
    have h0 : 2 * x 0 - x 1 = 0 := hg 0
    have h1 : -x 0 + 2 * x 1 - x 2 = 0 := hg 1
    have h2 : -x 1 + 2 * x 2 - x 3 - x 6 = 0 := hg 2
    have h3 : -x 2 + 2 * x 3 - x 4 = 0 := hg 3
    have h4 : -x 3 + 2 * x 4 - x 5 = 0 := hg 4
    have h5 : -x 4 + 2 * x 5 = 0 := hg 5
    have h6 : -x 2 + 2 * x 6 = 0 := hg 6
    have e1 : x 1 = 2 * x 0 := by linear_combination -h0
    have e2 : x 2 = 3 * x 0 := by linear_combination -h1 + 2 * e1
    have e6 : 2 * x 6 = 3 * x 0 := by linear_combination h6 + e2
    have e3 : x 3 = 4 * x 0 - x 6 := by linear_combination -h2 - e1 + 2 * e2
    have e4 : x 4 = 2 * x 0 := by linear_combination -h3 + 2 * e3 - e2 - e6
    have e5 : x 5 = x 6 := by linear_combination -h4 - e3 + 2 * e4
    have ex0 : x 0 = 0 := by linear_combination h5 - 2 * e5 + e4 - e6
    exact ⟨ex0, by linear_combination e1 + 2 * ex0, by linear_combination e2 + 3 * ex0,
      by linear_combination e4 + 2 * ex0, by linear_combination e3 + 4 * ex0, e5,
      by linear_combination e6 + 3 * ex0⟩
  have gen8 : ∀ (R : Type) [CommRing R] (x : Fin 8 → R), (∀ i, gradE8 x i = 0) →
      ∀ i, x i = 0 := by
    intro R _ x hg
    have h0 : 2 * x 0 - x 1 = 0 := hg 0
    have h1 : -x 0 + 2 * x 1 - x 2 = 0 := hg 1
    have h2 : -x 1 + 2 * x 2 - x 3 - x 7 = 0 := hg 2
    have h3 : -x 2 + 2 * x 3 - x 4 = 0 := hg 3
    have h4 : -x 3 + 2 * x 4 - x 5 = 0 := hg 4
    have h5 : -x 4 + 2 * x 5 - x 6 = 0 := hg 5
    have h6 : -x 5 + 2 * x 6 = 0 := hg 6
    have h7 : -x 2 + 2 * x 7 = 0 := hg 7
    have e1 : x 1 = 2 * x 0 := by linear_combination -h0
    have e2 : x 2 = 3 * x 0 := by linear_combination -h1 + 2 * e1
    have e7 : 2 * x 7 = 3 * x 0 := by linear_combination h7 + e2
    have e3 : x 3 = 4 * x 0 - x 7 := by linear_combination -h2 - e1 + 2 * e2
    have e4 : x 4 = 2 * x 0 := by linear_combination -h3 + 2 * e3 - e2 - e7
    have e5 : x 5 = x 7 := by linear_combination -h4 - e3 + 2 * e4
    have e6 : x 6 = x 0 := by linear_combination -h5 - e4 + 2 * e5 + e7
    have ex0 : x 0 = 0 := by linear_combination e7 + 2 * h6 + 2 * e5 - 4 * e6
    have f7 : x 7 = 0 := by linear_combination -h6 - e5 + 2 * e6 + 2 * ex0
    have f1 : x 1 = 0 := by linear_combination e1 + 2 * ex0
    have f2 : x 2 = 0 := by linear_combination e2 + 3 * ex0
    have f3 : x 3 = 0 := by linear_combination e3 + 4 * ex0 - f7
    have f4 : x 4 = 0 := by linear_combination e4 + 2 * ex0
    have f5 : x 5 = 0 := by linear_combination e5 + f7
    have f6 : x 6 = 0 := by linear_combination e6 + ex0
    intro i
    fin_cases i
    exacts [ex0, f1, f2, f3, f4, f5, f6, f7]
  have c7 : ∀ x : Fin 7 → Int, qE7 x = 0 → ∀ i, x i = 0 := by
    intro x hq
    unfold qE7 at hq
    have hs : 6 * (2 * x 0 - x 1) ^ 2 + 2 * (3 * x 1 - 2 * x 2) ^ 2 + 6 * (2 * x 6 - x 2) ^ 2 +
        6 * (2 * x 5 - x 4) ^ 2 + 2 * (3 * x 4 - 2 * x 3) ^ 2 + (4 * x 3 - 3 * x 2) ^ 2 +
        x 2 ^ 2 = 0 := by linear_combination 24 * hq
    have p1 := sq_nonneg (2 * x 0 - x 1)
    have p2 := sq_nonneg (3 * x 1 - 2 * x 2)
    have p3 := sq_nonneg (2 * x 6 - x 2)
    have p4 := sq_nonneg (2 * x 5 - x 4)
    have p5 := sq_nonneg (3 * x 4 - 2 * x 3)
    have p6 := sq_nonneg (4 * x 3 - 3 * x 2)
    have p7 := sq_nonneg (x 2)
    have r1 : 2 * x 0 - x 1 = 0 := (pow_eq_zero_iff two_ne_zero).mp (by linarith)
    have r2 : 3 * x 1 - 2 * x 2 = 0 := (pow_eq_zero_iff two_ne_zero).mp (by linarith)
    have r3 : 2 * x 6 - x 2 = 0 := (pow_eq_zero_iff two_ne_zero).mp (by linarith)
    have r4 : 2 * x 5 - x 4 = 0 := (pow_eq_zero_iff two_ne_zero).mp (by linarith)
    have r5 : 3 * x 4 - 2 * x 3 = 0 := (pow_eq_zero_iff two_ne_zero).mp (by linarith)
    have r6 : 4 * x 3 - 3 * x 2 = 0 := (pow_eq_zero_iff two_ne_zero).mp (by linarith)
    have r7 : x 2 = 0 := (pow_eq_zero_iff two_ne_zero).mp (by linarith)
    have z3 : x 3 = 0 := by omega
    have z4 : x 4 = 0 := by omega
    have z5 : x 5 = 0 := by omega
    have z6 : x 6 = 0 := by omega
    have z1 : x 1 = 0 := by omega
    have z0 : x 0 = 0 := by omega
    intro i
    fin_cases i
    exacts [z0, z1, r7, z3, z4, z5, z6]
  have c8 : ∀ x : Fin 8 → Int, qE8 x = 0 → ∀ i, x i = 0 := by
    intro x hq
    unfold qE8 at hq
    have hs : 30 * (2 * x 0 - x 1) ^ 2 + 10 * (3 * x 1 - 2 * x 2) ^ 2 +
        30 * (2 * x 7 - x 2) ^ 2 + 30 * (2 * x 6 - x 5) ^ 2 + 10 * (3 * x 5 - 2 * x 4) ^ 2 +
        5 * (4 * x 4 - 3 * x 3) ^ 2 + 3 * (5 * x 3 - 4 * x 2) ^ 2 + 2 * x 2 ^ 2 = 0 := by
      linear_combination 120 * hq
    have p1 := sq_nonneg (2 * x 0 - x 1)
    have p2 := sq_nonneg (3 * x 1 - 2 * x 2)
    have p3 := sq_nonneg (2 * x 7 - x 2)
    have p4 := sq_nonneg (2 * x 6 - x 5)
    have p5 := sq_nonneg (3 * x 5 - 2 * x 4)
    have p6 := sq_nonneg (4 * x 4 - 3 * x 3)
    have p7 := sq_nonneg (5 * x 3 - 4 * x 2)
    have p8 := sq_nonneg (x 2)
    have r1 : 2 * x 0 - x 1 = 0 := (pow_eq_zero_iff two_ne_zero).mp (by linarith)
    have r2 : 3 * x 1 - 2 * x 2 = 0 := (pow_eq_zero_iff two_ne_zero).mp (by linarith)
    have r3 : 2 * x 7 - x 2 = 0 := (pow_eq_zero_iff two_ne_zero).mp (by linarith)
    have r4 : 2 * x 6 - x 5 = 0 := (pow_eq_zero_iff two_ne_zero).mp (by linarith)
    have r5 : 3 * x 5 - 2 * x 4 = 0 := (pow_eq_zero_iff two_ne_zero).mp (by linarith)
    have r6 : 4 * x 4 - 3 * x 3 = 0 := (pow_eq_zero_iff two_ne_zero).mp (by linarith)
    have r7 : 5 * x 3 - 4 * x 2 = 0 := (pow_eq_zero_iff two_ne_zero).mp (by linarith)
    have r8 : x 2 = 0 := (pow_eq_zero_iff two_ne_zero).mp (by linarith)
    have z3 : x 3 = 0 := by omega
    have z4 : x 4 = 0 := by omega
    have z5 : x 5 = 0 := by omega
    have z6 : x 6 = 0 := by omega
    have z7 : x 7 = 0 := by omega
    have z1 : x 1 = 0 := by omega
    have z0 : x 0 = 0 := by omega
    intro i
    fin_cases i
    exacts [z0, z1, r8, z3, z4, z5, z6, z7]
  have d7two : ∀ (R : Type) [CommRing R], (2 : R) = 0 → ∃ x : Fin 7 → R, x 0 = 1 ∧ qE7 x = 0 := by
    intro R _ two
    refine ⟨![1, 0, 1, 0, 0, 0, 0], rfl, ?_⟩
    show (1 : R) * 1 + 0 * 0 + 1 * 1 + 0 * 0 + 0 * 0 + 0 * 0 + 0 * 0
      - 1 * 0 - 0 * 1 - 1 * 0 - 0 * 0 - 0 * 0 - 1 * 0 = 0
    linear_combination two
  have d7i : ∀ (R : Type) [CommRing R] (i : R), i * i + 1 = 0 →
      ∃ x : Fin 7 → R, x 0 = 1 ∧ qE7 x = 0 := by
    intro R _ i hi
    refine ⟨![1, 0, i, 0, 0, 0, 0], rfl, ?_⟩
    show (1 : R) * 1 + 0 * 0 + i * i + 0 * 0 + 0 * 0 + 0 * 0 + 0 * 0
      - 1 * 0 - 0 * i - i * 0 - 0 * 0 - 0 * 0 - i * 0 = 0
    linear_combination hi
  have d8two : ∀ (R : Type) [CommRing R], (2 : R) = 0 → ∃ x : Fin 8 → R, x 0 = 1 ∧ qE8 x = 0 := by
    intro R _ two
    refine ⟨![1, 0, 1, 0, 0, 0, 0, 0], rfl, ?_⟩
    show (1 : R) * 1 + 0 * 0 + 1 * 1 + 0 * 0 + 0 * 0 + 0 * 0 + 0 * 0 + 0 * 0
      - 1 * 0 - 0 * 1 - 1 * 0 - 0 * 0 - 0 * 0 - 0 * 0 - 1 * 0 = 0
    linear_combination two
  have d8i : ∀ (R : Type) [CommRing R] (i : R), i * i + 1 = 0 →
      ∃ x : Fin 8 → R, x 0 = 1 ∧ qE8 x = 0 := by
    intro R _ i hi
    refine ⟨![1, 0, i, 0, 0, 0, 0, 0], rfl, ?_⟩
    show (1 : R) * 1 + 0 * 0 + i * i + 0 * 0 + 0 * 0 + 0 * 0 + 0 * 0 + 0 * 0
      - 1 * 0 - 0 * i - i * 0 - 0 * 0 - 0 * 0 - 0 * 0 - i * 0 = 0
    linear_combination hi
  refine ⟨⟨?_, ?_, c7, ⟨d7two, d7i⟩, ?_⟩, ⟨gen8, c8, ⟨d8two, d8i⟩⟩, ?_⟩
  · intro R _ _ x hq hg
    obtain ⟨a0, a1, a2, a4, f3, f5, t⟩ := gen7 R x hg
    unfold qE7 at hq
    rw [a0, a1, a2, a4, f3, f5] at hq
    have hs : x 6 * x 6 = 0 := by linear_combination hq - x 6 * t
    have z6 : x 6 = 0 := mul_self_eq_zero.mp hs
    have z3 : x 3 = 0 := by rw [f3, z6, neg_zero]
    have z5 : x 5 = 0 := by rw [f5, z6]
    intro i
    fin_cases i
    exacts [a0, a1, a2, z3, a4, z5, z6]
  · intro R _ two x
    constructor
    · constructor
      · intro hg
        obtain ⟨a0, a1, a2, a4, f3, f5, t⟩ := gen7 R x hg
        exact ⟨a0, a1, a2, a4, by linear_combination f3 - t - f5, by linear_combination -f5⟩
      · rintro ⟨a0, a1, a2, a4, b3, b6⟩ i
        fin_cases i
        · show 2 * x 0 - x 1 = 0
          linear_combination 2 * a0 - a1
        · show -x 0 + 2 * x 1 - x 2 = 0
          linear_combination -a0 + 2 * a1 - a2
        · show -x 1 + 2 * x 2 - x 3 - x 6 = 0
          linear_combination -a1 + 2 * a2 - b3 - b6 - x 5 * two
        · show -x 2 + 2 * x 3 - x 4 = 0
          linear_combination -a2 + 2 * b3 - a4 + x 5 * two
        · show -x 3 + 2 * x 4 - x 5 = 0
          linear_combination -b3 + 2 * a4 - x 5 * two
        · show -x 4 + 2 * x 5 = 0
          linear_combination -a4 + x 5 * two
        · show -x 2 + 2 * x 6 = 0
          linear_combination -a2 + 2 * b6 + x 5 * two
    · intro hg
      obtain ⟨a0, a1, a2, a4, f3, f5, t⟩ := gen7 R x hg
      unfold qE7
      rw [a0, a1, a2, a4, f3, f5]
      linear_combination x 6 * t
  · intro k
    constructor
    · rintro ⟨x, y, hq, ⟨i, hi⟩, _⟩
      exact hi (c7 x hq i)
    · intro R _ i hi
      obtain ⟨x, hx0, hq⟩ := d7i R i hi
      exact ⟨x, fun _ => 1, hx0, rfl, hq⟩
  · intro a b c h
    have hm : 4 * a * c - b * b = -1 := by
      rcases h with h | h
      · exfalso
        obtain ⟨k, hk | hk⟩ := Int.even_or_odd' b
        · subst hk
          have h4 : (4 : ℤ) ∣ 1 := ⟨a * c - k * k, by linear_combination -h⟩
          norm_num at h4
        · subst hk
          have h4 : (4 : ℤ) ∣ 2 := ⟨a * c - k * k - k, by linear_combination -h⟩
          norm_num at h4
      · exact h
    refine ⟨hm, ?_⟩
    by_cases ha : a = 0
    · refine ⟨1, 0, Or.inl one_ne_zero, ?_⟩
      unfold qBin
      rw [ha]
      ring
    · refine ⟨1 - b, 2 * a, Or.inr (mul_ne_zero two_ne_zero ha), ?_⟩
      unfold qBin
      linear_combination a * hm
