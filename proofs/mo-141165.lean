import OMAStatements.S_mo_141165
import Mathlib

/-!
`natChoose` is `Nat.choose` and `sumTo` is a `Finset.range` sum. Using `h i = h (n - i)`,
`2 f_k = ∑ (C(i,k) + C(n-i,k)) h_i`; for each pair `a + b = n` with `a ≤ m = n/2 ≤ m' ≤ b`
the identity `(k+1) C(a,k+1) = (a-k) C(a,k)` turns the pair inequality into
`2(m-a)(y-x)(x'+y') + 2(m'-m)(y-y')x' + 2(m'-m)y'(x'-x) ≥ 0` with `x = C(a,k)` etc.,
strict for `a = 0` (which carries `h_0 = 1`). The closed forms follow from the same identities,
monotonicity and the three barriers from the closed forms, and the witnesses are checked by
`decide` with `h = (1,9,9,1)` and `h = (1,116,366,116,1)`.
-/

open OMA.S_mo_141165 in
theorem OMA.solution : type_of% @OMA.S_mo_141165.main := by
  have hc : ∀ n k, natChoose n k = n.choose k := by
    intro n
    induction n with
    | zero =>
      intro k
      cases k <;> rfl
    | succ n ih =>
      intro k
      cases k with
      | zero => rfl
      | succ k =>
        show natChoose n k + natChoose n (k + 1) = (n + 1).choose (k + 1)
        rw [ih, ih]
        exact (Nat.choose_succ_succ n k).symm
  have hs : ∀ n (g : ℕ → ℕ), sumTo n g = ∑ i ∈ Finset.range (n + 1), g i := by
    intro n g
    induction n with
    | zero =>
      show g 0 = ∑ i ∈ Finset.range (0 + 1), g i
      simp
    | succ n ih =>
      show sumTo n g + g (n + 1) = _
      rw [Finset.sum_range_succ, ih]
  have hf : ∀ n (P : SimplePolytopeH n) k,
      fVector n P k = ∑ i ∈ Finset.range (n + 1), i.choose k * P.h i := by
    intro n P k
    rw [fVector, hs]
    simp only [hc]
  have halg : ∀ (A M M' K x y x' y' X1 Y1 X1' Y1' : ℤ),
      (K + 1) * X1 = (A - K) * x → (K + 1) * Y1 = (M + M' - A - K) * y →
      (K + 1) * X1' = (M - K) * x' → (K + 1) * Y1' = (M' - K) * y' →
      2 * (K + 1) * ((X1 + Y1) * (x' + y') - (x + y) * (X1' + Y1')) =
        (M + M' - A - A - (M' - M)) * (y - x) * (x' + y') + 2 * ((M' - M) * (y - y') * x') +
          2 * ((M' - M) * y' * (x' - x)) := by
    intro A M M' K x y x' y' X1 Y1 X1' Y1' e1 e2 e3 e4
    linear_combination (2 * (x' + y')) * e1 + (2 * (x' + y')) * e2 - (2 * (x + y)) * e3 -
      (2 * (x + y)) * e4
  have hcore : ∀ (A M M' K x y x' y' X1 Y1 X1' Y1' : ℤ),
      (K + 1) * X1 = (A - K) * x → (K + 1) * Y1 = (M + M' - A - K) * y →
      (K + 1) * X1' = (M - K) * x' → (K + 1) * Y1' = (M' - K) * y' →
      0 ≤ K → A ≤ M → M ≤ M' → 0 ≤ x → x ≤ x' → x' ≤ y' → y' ≤ y →
      0 ≤ (X1 + Y1) * (x' + y') - (x + y) * (X1' + Y1') ∧
      (A < M → 0 < x' + y' → x < y → 0 < (X1 + Y1) * (x' + y') - (x + y) * (X1' + Y1')) := by
    intro A M M' K x y x' y' X1 Y1 X1' Y1' e1 e2 e3 e4 hK hAM hMM hx hxx hxy hyy
    have H := halg A M M' K x y x' y' X1 Y1 X1' Y1' e1 e2 e3 e4
    have hT1 : 0 ≤ (M + M' - A - A - (M' - M)) * (y - x) * (x' + y') :=
      mul_nonneg (mul_nonneg (by linarith) (by linarith)) (by linarith)
    have hT2 : 0 ≤ (M' - M) * (y - y') * x' :=
      mul_nonneg (mul_nonneg (by linarith) (by linarith)) (by linarith)
    have hT3 : 0 ≤ (M' - M) * y' * (x' - x) :=
      mul_nonneg (mul_nonneg (by linarith) (by linarith)) (by linarith)
    have hk1 : 0 < 2 * (K + 1) := by linarith
    constructor
    · have h0 : 2 * (K + 1) * 0 ≤
          2 * (K + 1) * ((X1 + Y1) * (x' + y') - (x + y) * (X1' + Y1')) := by
        rw [mul_zero, H]
        linarith
      exact le_of_mul_le_mul_left h0 hk1
    · intro hA hS hyx
      have hT1' : 0 < (M + M' - A - A - (M' - M)) * (y - x) * (x' + y') :=
        mul_pos (mul_pos (by linarith) (by linarith)) hS
      have h0 : 2 * (K + 1) * 0 <
          2 * (K + 1) * ((X1 + Y1) * (x' + y') - (x + y) * (X1' + Y1')) := by
        rw [mul_zero, H]
        linarith
      exact lt_of_mul_lt_mul_left h0 hk1.le
  have hid : ∀ a k : ℕ, ((k : ℤ) + 1) * (a.choose (k + 1) : ℤ) = ((a : ℤ) - k) * (a.choose k : ℤ) := by
    intro a k
    rcases le_or_gt k a with h | h
    · have h1 := Nat.choose_succ_right_eq a k
      have h' : ((a.choose (k + 1) * (k + 1) : ℕ) : ℤ) = ((a.choose k * (a - k) : ℕ) : ℤ) := by
        rw [h1]
      push_cast [Nat.cast_sub h] at h'
      linear_combination h'
    · rw [Nat.choose_eq_zero_of_lt h, Nat.choose_eq_zero_of_lt (by omega)]
      simp
  have hpair : ∀ k n a b : ℕ, 1 ≤ k → 2 * k + 1 ≤ n → a + b = n → a ≤ n / 2 →
      (a.choose k + b.choose k) * ((n / 2).choose (k + 1) + ((n + 1) / 2).choose (k + 1)) ≤
        (a.choose (k + 1) + b.choose (k + 1)) * ((n / 2).choose k + ((n + 1) / 2).choose k) ∧
      (a = 0 →
      (a.choose k + b.choose k) * ((n / 2).choose (k + 1) + ((n + 1) / 2).choose (k + 1)) <
        (a.choose (k + 1) + b.choose (k + 1)) * ((n / 2).choose k + ((n + 1) / 2).choose k)) := by
    intro k n a b hk hn hab ham
    have hm1 : n / 2 ≤ (n + 1) / 2 := by omega
    have hbm : (n + 1) / 2 ≤ b := by omega
    have hx : a.choose k ≤ (n / 2).choose k := Nat.choose_le_choose k ham
    have hy : ((n + 1) / 2).choose k ≤ b.choose k := Nat.choose_le_choose k hbm
    have hxy : (n / 2).choose k ≤ ((n + 1) / 2).choose k := Nat.choose_le_choose k hm1
    have hy'pos : 0 < ((n + 1) / 2).choose k := Nat.choose_pos (by omega)
    have hbZ : ((n / 2 : ℕ) : ℤ) + (((n + 1) / 2 : ℕ) : ℤ) - (a : ℤ) = (b : ℤ) := by omega
    have e2 : ((k : ℤ) + 1) * (b.choose (k + 1) : ℤ) =
        (((n / 2 : ℕ) : ℤ) + (((n + 1) / 2 : ℕ) : ℤ) - (a : ℤ) - k) * (b.choose k : ℤ) := by
      rw [hbZ]
      exact hid b k
    obtain ⟨h1, h2⟩ := hcore (a : ℤ) ((n / 2 : ℕ) : ℤ) (((n + 1) / 2 : ℕ) : ℤ) (k : ℤ)
      (a.choose k : ℤ) (b.choose k : ℤ) ((n / 2).choose k : ℤ) (((n + 1) / 2).choose k : ℤ)
      (a.choose (k + 1) : ℤ) (b.choose (k + 1) : ℤ) ((n / 2).choose (k + 1) : ℤ)
      (((n + 1) / 2).choose (k + 1) : ℤ) (hid a k) e2 (hid (n / 2) k) (hid ((n + 1) / 2) k)
      (by positivity) (by exact_mod_cast ham) (by exact_mod_cast hm1) (by positivity)
      (by exact_mod_cast hx) (by exact_mod_cast hxy) (by exact_mod_cast hy)
    constructor
    · have h3 : ((a.choose k : ℤ) + b.choose k) *
          (((n / 2).choose (k + 1) : ℤ) + ((n + 1) / 2).choose (k + 1)) ≤
          ((a.choose (k + 1) : ℤ) + b.choose (k + 1)) *
          (((n / 2).choose k : ℤ) + ((n + 1) / 2).choose k) := by linarith
      exact_mod_cast h3
    · intro ha
      subst ha
      have hbpos : 0 < b.choose k := Nat.choose_pos (by omega)
      have h0 : Nat.choose 0 k = 0 := Nat.choose_eq_zero_of_lt (by omega)
      have h4 := h2 (by omega) (by omega) (by rw [h0]; exact_mod_cast hbpos)
      have h3 : ((Nat.choose 0 k : ℤ) + b.choose k) *
          (((n / 2).choose (k + 1) : ℤ) + ((n + 1) / 2).choose (k + 1)) <
          ((Nat.choose 0 (k + 1) : ℤ) + b.choose (k + 1)) *
          (((n / 2).choose k : ℤ) + ((n + 1) / 2).choose k) := by linarith
      exact_mod_cast h3
  have part1 : ∀ k n : ℕ, 1 ≤ k → 2 * k + 1 ≤ n → 0 < nikulinDen k n ∧
      ∀ P : SimplePolytopeH n,
        (n - k) * fVector n P k * nikulinDen k n < fVector n P (k + 1) * nikulinNum k n := by
    intro k n hk hn
    have hD : 0 < (n / 2).choose (k + 1) + ((n + 1) / 2).choose (k + 1) := by
      have := Nat.choose_pos (show k + 1 ≤ (n + 1) / 2 by omega)
      omega
    refine ⟨by simp only [nikulinDen, hc]; exact hD, fun P => ?_⟩
    simp only [nikulinDen, nikulinNum, hc, hf]
    have hrefl : ∀ j, ∑ i ∈ Finset.range (n + 1), (n - i).choose j * P.h i =
        ∑ i ∈ Finset.range (n + 1), i.choose j * P.h i := by
      intro j
      calc ∑ i ∈ Finset.range (n + 1), (n - i).choose j * P.h i =
          ∑ i ∈ Finset.range (n + 1), (fun i => i.choose j * P.h i) (n + 1 - 1 - i) := by
            apply Finset.sum_congr rfl
            intro i hi
            rw [Finset.mem_range] at hi
            show (n - i).choose j * P.h i = (n + 1 - 1 - i).choose j * P.h (n + 1 - 1 - i)
            rw [show n + 1 - 1 - i = n - i by omega, ← P.h_symm i (by omega)]
        _ = ∑ i ∈ Finset.range (n + 1), i.choose j * P.h i := Finset.sum_range_reflect (fun i => i.choose j * P.h i) (n + 1)
    have hle : ∀ i ∈ Finset.range (n + 1),
        (i.choose k + (n - i).choose k) *
          ((n / 2).choose (k + 1) + ((n + 1) / 2).choose (k + 1)) * P.h i ≤
        (i.choose (k + 1) + (n - i).choose (k + 1)) *
          ((n / 2).choose k + ((n + 1) / 2).choose k) * P.h i := by
      intro i hi
      rw [Finset.mem_range] at hi
      apply Nat.mul_le_mul_right
      rcases le_or_gt i (n / 2) with h | h
      · exact (hpair k n i (n - i) hk hn (by omega) h).1
      · have := (hpair k n (n - i) i hk hn (by omega) (by omega)).1
        rw [add_comm (i.choose k), add_comm (i.choose (k + 1))]
        exact this
    have hlt : (Nat.choose 0 k + (n - 0).choose k) *
          ((n / 2).choose (k + 1) + ((n + 1) / 2).choose (k + 1)) * P.h 0 <
        (Nat.choose 0 (k + 1) + (n - 0).choose (k + 1)) *
          ((n / 2).choose k + ((n + 1) / 2).choose k) * P.h 0 := by
      rw [P.h_zero, mul_one, mul_one, Nat.sub_zero]
      exact (hpair k n 0 n hk hn (by omega) (by omega)).2 rfl
    have hsum := Finset.sum_lt_sum hle ⟨0, by simp, hlt⟩
    have eL : ∀ (j : ℕ) (E : ℕ), ∑ i ∈ Finset.range (n + 1), (i.choose j + (n - i).choose j) * E * P.h i =
        (∑ i ∈ Finset.range (n + 1), i.choose j * P.h i +
          ∑ i ∈ Finset.range (n + 1), (n - i).choose j * P.h i) * E := by
      intro j E
      rw [← Finset.sum_add_distrib, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro i _
      ring
    rw [eL, eL, hrefl, hrefl] at hsum
    have h2 : (∑ i ∈ Finset.range (n + 1), i.choose k * P.h i) *
          ((n / 2).choose (k + 1) + ((n + 1) / 2).choose (k + 1)) <
        (∑ i ∈ Finset.range (n + 1), i.choose (k + 1) * P.h i) *
          ((n / 2).choose k + ((n + 1) / 2).choose k) := by linarith
    have h3 := mul_lt_mul_of_pos_left h2 (show 0 < n - k by omega)
    linarith
  have hP2 : ∀ k d : ℕ, 1 ≤ k →
      nikulinNum k (2 * (k + d) + 1) * (d + 1) =
        (k + 1) * (k + 2 * d + 2) * nikulinDen k (2 * (k + d) + 1) ∧
      nikulinNum k (2 * (k + d) + 2) * (d + 1) =
        (k + 1) * (k + 2 * d + 2) * nikulinDen k (2 * (k + d) + 2) := by
    intro k d _
    have f1 := Nat.choose_succ_right_eq (k + d) k
    have f2 := Nat.choose_mul_succ_eq (k + d) k
    have f3 := Nat.choose_succ_right_eq (k + d + 1) k
    rw [show k + d - k = d by omega] at f1
    rw [show k + d + 1 - k = d + 1 by omega] at f2 f3
    simp only [nikulinNum, nikulinDen, hc]
    rw [show (2 * (k + d) + 1) / 2 = k + d by omega,
      show (2 * (k + d) + 1 + 1) / 2 = k + d + 1 by omega,
      show (2 * (k + d) + 2 + 1) / 2 = k + d + 1 by omega,
      show 2 * (k + d) + 1 - k = k + 2 * d + 1 by omega,
      show 2 * (k + d) + 2 - k = k + 2 * d + 2 by omega]
    constructor
    · zify at f1 f2 f3 ⊢
      linear_combination f2 - ((k : ℤ) + 2 * d + 2) * f1 - ((k : ℤ) + 2 * d + 2) * f3
    · zify at f3 ⊢
      linear_combination (-(2 * ((k : ℤ) + 2 * d + 2))) * f3
  have hbound : ∀ k n c : ℕ, 1 ≤ k → 2 * k + 1 ≤ n →
      (∀ d, (n = 2 * (k + d) + 1 ∨ n = 2 * (k + d) + 2) → (k + 1) * (k + 2 * d + 2) ≤ c * (d + 1)) →
      nikulinNum k n ≤ c * nikulinDen k n := by
    intro k n c hk hn hcd
    obtain ⟨m, hm⟩ : ∃ m, n = 2 * m + 1 ∨ n = 2 * m + 2 := ⟨(n - 1) / 2, by omega⟩
    obtain ⟨d, rfl⟩ : ∃ d, m = k + d := ⟨m - k, by omega⟩
    rcases hm with hm | hm
    · subst hm
      have A := (hP2 k d hk).1
      have hq := hcd d (Or.inl rfl)
      refine le_of_mul_le_mul_right ?_ (show 0 < d + 1 by omega)
      calc nikulinNum k (2 * (k + d) + 1) * (d + 1)
          = (k + 1) * (k + 2 * d + 2) * nikulinDen k (2 * (k + d) + 1) := A
        _ ≤ c * (d + 1) * nikulinDen k (2 * (k + d) + 1) := Nat.mul_le_mul_right _ hq
        _ = c * nikulinDen k (2 * (k + d) + 1) * (d + 1) := by ring
    · subst hm
      have A := (hP2 k d hk).2
      have hq := hcd d (Or.inr rfl)
      refine le_of_mul_le_mul_right ?_ (show 0 < d + 1 by omega)
      calc nikulinNum k (2 * (k + d) + 2) * (d + 1)
          = (k + 1) * (k + 2 * d + 2) * nikulinDen k (2 * (k + d) + 2) := A
        _ ≤ c * (d + 1) * nikulinDen k (2 * (k + d) + 2) := Nat.mul_le_mul_right _ hq
        _ = c * nikulinDen k (2 * (k + d) + 2) * (d + 1) := by ring
  have hfinal : ∀ k n c : ℕ, 1 ≤ k → 2 * k + 1 ≤ n → nikulinNum k n ≤ c * nikulinDen k n →
      ∀ P : SimplePolytopeH n, (n - k) * fVector n P k < c * fVector n P (k + 1) := by
    intro k n c hk hn hb P
    have h2 := (part1 k n hk hn).2 P
    have h3 : fVector n P (k + 1) * nikulinNum k n ≤ fVector n P (k + 1) * (c * nikulinDen k n) :=
      Nat.mul_le_mul_left _ hb
    refine lt_of_mul_lt_mul_right ?_ (Nat.zero_le (nikulinDen k n))
    calc (n - k) * fVector n P k * nikulinDen k n < fVector n P (k + 1) * nikulinNum k n := h2
      _ ≤ fVector n P (k + 1) * (c * nikulinDen k n) := h3
      _ = c * fVector n P (k + 1) * nikulinDen k n := by ring
  refine ⟨part1, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro k m hk hkm
    obtain ⟨d, rfl⟩ : ∃ d, m = k + d := ⟨m - k, by omega⟩
    rw [show k + d + 1 - k = d + 1 by omega, show 2 * (k + d) + 2 - k = k + 2 * d + 2 by omega]
    exact hP2 k d hk
  · intro k n hk hn
    obtain ⟨m, hm⟩ : ∃ m, n = 2 * m ∨ n = 2 * m + 1 := ⟨n / 2, by omega⟩
    rcases hm with hm | hm
    · obtain ⟨d, rfl⟩ : ∃ d, m = k + d + 1 := ⟨m - k - 1, by omega⟩
      subst hm
      have B1 := (hP2 k d hk).2
      have B2 := (hP2 k (d + 1) hk).1
      rw [show 2 * (k + (d + 1)) + 1 = 2 * (k + d) + 2 + 1 by ring] at B2
      rw [show 2 * (k + d + 1) = 2 * (k + d) + 2 by ring]
      generalize nikulinNum k (2 * (k + d) + 2 + 1) = N1 at B2 ⊢
      generalize nikulinDen k (2 * (k + d) + 2 + 1) = D1 at B2 ⊢
      generalize nikulinNum k (2 * (k + d) + 2) = N0 at B1 ⊢
      generalize nikulinDen k (2 * (k + d) + 2) = D0 at B1 ⊢
      have L : N1 * (d + 1 + 1) * (D0 * (d + 1)) =
          (k + 1) * (k + 2 * (d + 1) + 2) * D1 * (D0 * (d + 1)) := by rw [B2]
      have R : N0 * (d + 1) * (D1 * (d + 1 + 1)) =
          (k + 1) * (k + 2 * d + 2) * D0 * (D1 * (d + 1 + 1)) := by rw [B1]
      have hnn : 0 ≤ (k + 1) * D0 * D1 * k := Nat.zero_le _
      refine le_of_mul_le_mul_right ?_ (show 0 < (d + 1) * (d + 1 + 1) by positivity)
      linarith
    · obtain ⟨d, rfl⟩ : ∃ d, m = k + d := ⟨m - k, by omega⟩
      subst hm
      have A1 := (hP2 k d hk).1
      have A2 := (hP2 k d hk).2
      rw [show 2 * (k + d) + 1 + 1 = 2 * (k + d) + 2 by ring]
      generalize nikulinNum k (2 * (k + d) + 2) = N1 at A2 ⊢
      generalize nikulinDen k (2 * (k + d) + 2) = D1 at A2 ⊢
      generalize nikulinNum k (2 * (k + d) + 1) = N0 at A1 ⊢
      generalize nikulinDen k (2 * (k + d) + 1) = D0 at A1 ⊢
      have L : N1 * (d + 1) * D0 = (k + 1) * (k + 2 * d + 2) * D1 * D0 := by rw [A2]
      have R : N0 * (d + 1) * D1 = (k + 1) * (k + 2 * d + 2) * D0 * D1 := by rw [A1]
      refine le_of_mul_le_mul_right ?_ (show 0 < d + 1 by omega)
      linarith
  · intro n hn P
    exact hfinal 1 n 5 le_rfl (by omega)
      (hbound 1 n 5 le_rfl (by omega) (fun d hd => by rcases hd with hd | hd <;> linarith)) P
  · intro n hn P
    exact hfinal 3 n 24 (by norm_num) (by omega)
      (hbound 3 n 24 (by norm_num) (by omega) (fun d hd => by rcases hd with hd | hd <;> linarith)) P
  · intro n hn P
    exact hfinal 5 n 27 (by norm_num) (by omega)
      (hbound 5 n 27 (by norm_num) (by omega) (fun d hd => by
        have h1d : 1 ≤ d := by omega
        linarith)) P
  · refine ⟨⟨fun i => if i = 0 ∨ i = 3 then 1 else if i = 1 ∨ i = 2 then 9 else 0,
      by decide, by decide⟩, by decide⟩
  · refine ⟨⟨fun i => if i = 0 ∨ i = 4 then 1 else if i = 1 ∨ i = 3 then 116 else
      if i = 2 then 366 else 0, by decide, by decide⟩, by decide⟩
