import OMAStatements.S_mo_326224
import Mathlib

/-!
Admissibility alone is contradictory. Fix the first thread `i` and write `a n = X i n`.
The word `[i]` has value `a n` at level `n`, so its first hit gives `a (n0+1) = 2^n0`.
The word `[i,i,i]` has a first hit at some level `n+1` with `a (n+1) < 2^n`, which forces
`n0 < n` (otherwise `2^n` divides `a (n+1)`). Projecting its value `2^n` to level `n0+1`
gives `T (T h h) h = 2^(n0+1)` with `h = 2^n0`. But `T h h` projects to `2^n0` at level
`n0`, so it is `h` or `2^(n0+1)`, and in both cases `T (T h h) h = h`, a contradiction.
-/

open OMA.S_mo_326224 in
theorem OMA.solution : type_of% @OMA.S_mo_326224.main := by
  intro k _ _ _ hk _
  rintro ⟨T, X, A, hT, hX, hAdm, -⟩
  have i : Fin k := ⟨0, hk⟩
  have ha : ∀ n, entry n (X i n) := hX.entries i
  have hw1 : ∀ n, wordValue T X n [i] = X i n := by
    intro n
    simp only [wordValue, List.foldl_cons, List.foldl_nil]
    exact hT.leftIdentity n _ (ha n)
  have hw3 : ∀ n, wordValue T X n [i, i, i] = T n (T n (X i n) (X i n)) (X i n) := by
    intro n
    simp only [wordValue, List.foldl_cons, List.foldl_nil]
    rw [hT.leftIdentity n _ (ha n)]
  obtain ⟨n0, -, h1, -⟩ := hAdm [i] (by simp)
  rw [hw1] at h1
  obtain ⟨n, -, h3, hpre⟩ := hAdm [i, i, i] (by simp)
  have h31 : wordValue T X (n + 1) [i] < 2 ^ n := hpre 1 (by norm_num) (by simp)
  rw [hw1] at h31
  rw [hw3] at h3
  have hpos : ∀ m : ℕ, 0 < 2 ^ m := fun m => Nat.two_pow_pos m
  -- the level of the second hit is above the first one
  have hlt : n0 < n := by
    by_contra hcon
    have hle : n ≤ n0 := Nat.le_of_not_lt hcon
    have hc := hX.compatible i (n + 1) (n0 + 1) (by omega)
    rw [h1] at hc
    have hdvd : 2 ^ n ∣ project (n + 1) (2 ^ n0) := by
      unfold project
      split_ifs
      · exact pow_dvd_pow 2 (Nat.le_succ n)
      · exact (Nat.dvd_mod_iff (pow_dvd_pow 2 (Nat.le_succ n))).2 (pow_dvd_pow 2 hle)
    rw [hc] at hdvd
    have := Nat.le_of_dvd (ha (n + 1)).1 hdvd
    omega
  have hL : n0 + 1 ≤ n + 1 := by omega
  have ea := ha (n + 1)
  have eb := hT.closed (n + 1) _ _ ea ea
  have hc1 := hT.compatible (n0 + 1) (n + 1) _ _ hL eb ea
  have hc2 := hT.compatible (n0 + 1) (n + 1) _ _ hL ea ea
  have hpa := hX.compatible i (n0 + 1) (n + 1) hL
  rw [h3, hc2, hpa, h1] at hc1
  have hp1 : project (n0 + 1) (2 ^ n) = 2 ^ (n0 + 1) := by
    unfold project
    rw [if_pos (Nat.mod_eq_zero_of_dvd (pow_dvd_pow 2 (Nat.succ_le_of_lt hlt)))]
  rw [hp1] at hc1
  have eh := ha (n0 + 1)
  rw [h1] at eh
  have eβ := hT.closed (n0 + 1) _ _ eh eh
  have hc3 := hT.compatible n0 (n0 + 1) _ _ (Nat.le_succ n0) eh eh
  have hp0 : project n0 (2 ^ n0) = 2 ^ n0 := by
    unfold project
    rw [if_pos (Nat.mod_self _)]
  rw [hp0, hT.leftIdentity n0 (2 ^ n0) ⟨hpos n0, le_refl _⟩] at hc3
  obtain ⟨β, hβ⟩ : ∃ β, β = T (n0 + 1) (2 ^ n0) (2 ^ n0) := ⟨_, rfl⟩
  rw [← hβ] at hc1 hc3 eβ
  have hmod : β % 2 ^ n0 = 0 := by
    by_contra hne
    unfold project at hc3
    rw [if_neg hne] at hc3
    have := Nat.mod_lt β (hpos n0)
    omega
  obtain ⟨q, hq⟩ := Nat.dvd_of_mod_eq_zero hmod
  have hP := hpos n0
  have h2 : 2 ^ (n0 + 1) = 2 ^ n0 * 2 := pow_succ 2 n0
  obtain ⟨hβ1, hβ2⟩ := eβ
  rw [h2] at hβ2 hc1
  have hq2 : q ≤ 2 := by
    rw [hq] at hβ2
    exact Nat.le_of_mul_le_mul_left hβ2 hP
  have hq1 : q ≠ 0 := by
    rintro rfl
    omega
  have hq' : q = 1 ∨ q = 2 := by omega
  rcases hq' with rfl | rfl
  · rw [mul_one] at hq
    rw [hq] at hc1
    rw [hq] at hβ
    omega
  · rw [hq, ← h2, hT.leftIdentity (n0 + 1) _ eh] at hc1
    omega
