import OMAStatements.S_mo_163340
import Mathlib

/-!
The sums `sumRange` are rewritten as `Finset` sums. For a balanced urn and a homogeneous `P` of
degree `d`, a weighted sum of the coefficients of `urnStep M P` is reindexed (with
`Finset.sum_bij_ne_zero`) into a weighted sum over the coefficients of `P`; this gives
homogeneity, the total-mass recursion and the first-moment recursion. The Pólya formula is
proved by induction with Pascal's rule, the Ehrenfest formulas from the two recursions, and the
Friedman values are computed by `decide +kernel`.
-/

open OMA.S_mo_163340 in
theorem OMA.solution : type_of% @OMA.S_mo_163340.main := by
  have hsum : ∀ (m : ℕ) (h : ℕ → ℤ), sumRange m h = ∑ i ∈ Finset.range m, h i := by
    intro m h
    induction m with
    | zero => simp [sumRange]
    | succ k ih =>
      show sumRange k h + h k = _
      rw [ih, Finset.sum_range_succ]
  have hsplit : ∀ (M : UrnMatrix) (P : BivarPoly) (A B : ℕ), urnStep M P A B =
      (if M.αp1 ≤ A + 1 ∧ M.β ≤ B then
        ((A + 1 - M.αp1 : ℕ) : ℤ) * P (A + 1 - M.αp1) (B - M.β) else 0) +
      (if M.γ ≤ A ∧ M.δp1 ≤ B + 1 then
        ((B + 1 - M.δp1 : ℕ) : ℤ) * P (A - M.γ) (B + 1 - M.δp1) else 0) :=
    fun _ _ _ _ => rfl
  have G1 : ∀ (M : UrnMatrix) (s d : ℕ) (P : BivarPoly) (w : ℕ → ℤ),
      isBalanced M s → isHomog d P →
      ∑ A ∈ Finset.range (d + s + 1), w A *
        (if M.αp1 ≤ A + 1 ∧ M.β ≤ d + s - A then
          ((A + 1 - M.αp1 : ℕ) : ℤ) * P (A + 1 - M.αp1) (d + s - A - M.β) else 0) =
      ∑ a ∈ Finset.range (d + 1), P a (d - a) * ((a : ℤ) * w (a + M.αp1 - 1)) := by
    intro M s d P w hb hP
    obtain ⟨hb1, hb2⟩ := hb
    symm
    refine Finset.sum_bij_ne_zero (fun a _ _ => a + M.αp1 - 1) ?_ ?_ ?_ ?_
    · intro a ha hne
      have h0 : a ≠ 0 := by
        rintro rfl
        simp at hne
      rw [Finset.mem_range] at ha
      show a + M.αp1 - 1 ∈ Finset.range (d + s + 1)
      rw [Finset.mem_range]
      omega
    · intro a₁ _ h₁ a₂ _ h₂ he
      have h01 : a₁ ≠ 0 := by
        rintro rfl
        simp at h₁
      have h02 : a₂ ≠ 0 := by
        rintro rfl
        simp at h₂
      have he' : a₁ + M.αp1 - 1 = a₂ + M.αp1 - 1 := he
      omega
    · intro b hb hne
      rw [Finset.mem_range] at hb
      by_cases hc : M.αp1 ≤ b + 1 ∧ M.β ≤ d + s - b
      · rw [if_pos hc] at hne
        have hP' : P (b + 1 - M.αp1) (d + s - b - M.β) ≠ 0 := by
          intro h0
          rw [h0, mul_zero, mul_zero] at hne
          exact hne rfl
        have hnz : b + 1 - M.αp1 ≠ 0 := by
          intro h0
          rw [h0, Nat.cast_zero, zero_mul, mul_zero] at hne
          exact hne rfl
        have hs : (b + 1 - M.αp1) + (d + s - b - M.β) = d := by
          by_contra hne2
          exact hP' (hP _ _ hne2)
        refine ⟨b + 1 - M.αp1, Finset.mem_range.mpr (by omega), ?_, ?_⟩
        · have e1 : b + 1 - M.αp1 + M.αp1 - 1 = b := by omega
          have e2 : d - (b + 1 - M.αp1) = d + s - b - M.β := by omega
          show P (b + 1 - M.αp1) (d - (b + 1 - M.αp1)) *
            (((b + 1 - M.αp1 : ℕ) : ℤ) * w (b + 1 - M.αp1 + M.αp1 - 1)) ≠ 0
          rw [e1, e2]
          intro h0
          apply hne
          linear_combination h0
        · show b + 1 - M.αp1 + M.αp1 - 1 = b
          omega
      · rw [if_neg hc, mul_zero] at hne
        exact absurd rfl hne
    · intro a ha hne
      have h0 : a ≠ 0 := by
        rintro rfl
        simp at hne
      rw [Finset.mem_range] at ha
      show P a (d - a) * ((a : ℤ) * w (a + M.αp1 - 1)) = w (a + M.αp1 - 1) *
        (if M.αp1 ≤ a + M.αp1 - 1 + 1 ∧ M.β ≤ d + s - (a + M.αp1 - 1) then
          ((a + M.αp1 - 1 + 1 - M.αp1 : ℕ) : ℤ) *
            P (a + M.αp1 - 1 + 1 - M.αp1) (d + s - (a + M.αp1 - 1) - M.β) else 0)
      rw [if_pos (by omega)]
      have e1 : a + M.αp1 - 1 + 1 - M.αp1 = a := by omega
      have e2 : d + s - (a + M.αp1 - 1) - M.β = d - a := by omega
      rw [e1, e2]
      ring
  have G2 : ∀ (M : UrnMatrix) (s d : ℕ) (P : BivarPoly) (w : ℕ → ℤ),
      isBalanced M s → isHomog d P →
      ∑ A ∈ Finset.range (d + s + 1), w A *
        (if M.γ ≤ A ∧ M.δp1 ≤ d + s - A + 1 then
          ((d + s - A + 1 - M.δp1 : ℕ) : ℤ) * P (A - M.γ) (d + s - A + 1 - M.δp1) else 0) =
      ∑ a ∈ Finset.range (d + 1), P a (d - a) * (((d - a : ℕ) : ℤ) * w (a + M.γ)) := by
    intro M s d P w hb hP
    obtain ⟨hb1, hb2⟩ := hb
    symm
    refine Finset.sum_bij_ne_zero (fun a _ _ => a + M.γ) ?_ ?_ ?_ ?_
    · intro a ha hne
      have h0 : d - a ≠ 0 := by
        intro h0
        rw [h0, Nat.cast_zero, zero_mul, mul_zero] at hne
        exact hne rfl
      rw [Finset.mem_range] at ha
      show a + M.γ ∈ Finset.range (d + s + 1)
      rw [Finset.mem_range]
      omega
    · intro a₁ _ _ a₂ _ _ he
      have he' : a₁ + M.γ = a₂ + M.γ := he
      omega
    · intro b hb hne
      rw [Finset.mem_range] at hb
      by_cases hc : M.γ ≤ b ∧ M.δp1 ≤ d + s - b + 1
      · rw [if_pos hc] at hne
        have hP' : P (b - M.γ) (d + s - b + 1 - M.δp1) ≠ 0 := by
          intro h0
          rw [h0, mul_zero, mul_zero] at hne
          exact hne rfl
        have hs : (b - M.γ) + (d + s - b + 1 - M.δp1) = d := by
          by_contra hne2
          exact hP' (hP _ _ hne2)
        refine ⟨b - M.γ, Finset.mem_range.mpr (by omega), ?_, ?_⟩
        · have e1 : b - M.γ + M.γ = b := by omega
          have e2 : d - (b - M.γ) = d + s - b + 1 - M.δp1 := by omega
          show P (b - M.γ) (d - (b - M.γ)) *
            (((d - (b - M.γ) : ℕ) : ℤ) * w (b - M.γ + M.γ)) ≠ 0
          rw [e1, e2]
          intro h0
          apply hne
          linear_combination h0
        · show b - M.γ + M.γ = b
          omega
      · rw [if_neg hc, mul_zero] at hne
        exact absurd rfl hne
    · intro a ha hne
      have h0 : d - a ≠ 0 := by
        intro h0
        rw [h0, Nat.cast_zero, zero_mul, mul_zero] at hne
        exact hne rfl
      rw [Finset.mem_range] at ha
      show P a (d - a) * (((d - a : ℕ) : ℤ) * w (a + M.γ)) = w (a + M.γ) *
        (if M.γ ≤ a + M.γ ∧ M.δp1 ≤ d + s - (a + M.γ) + 1 then
          ((d + s - (a + M.γ) + 1 - M.δp1 : ℕ) : ℤ) *
            P (a + M.γ - M.γ) (d + s - (a + M.γ) + 1 - M.δp1) else 0)
      rw [if_pos (by omega)]
      have e1 : a + M.γ - M.γ = a := by omega
      have e2 : d + s - (a + M.γ) + 1 - M.δp1 = d - a := by omega
      rw [e1, e2]
      ring
  have G : ∀ (M : UrnMatrix) (s d : ℕ) (P : BivarPoly) (w : ℕ → ℤ),
      isBalanced M s → isHomog d P →
      ∑ A ∈ Finset.range (d + s + 1), w A * urnStep M P A (d + s - A) =
      ∑ a ∈ Finset.range (d + 1), P a (d - a) * ((a : ℤ) * w (a + M.αp1 - 1)) +
      ∑ a ∈ Finset.range (d + 1), P a (d - a) * (((d - a : ℕ) : ℤ) * w (a + M.γ)) := by
    intro M s d P w hb hP
    rw [← G1 M s d P w hb hP, ← G2 M s d P w hb hP, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro A _
    rw [hsplit, mul_add]
  have Hom : ∀ (M : UrnMatrix) (s d : ℕ) (P : BivarPoly),
      isBalanced M s → isHomog d P → isHomog (d + s) (urnStep M P) := by
    intro M s d P hb hP a b hab
    obtain ⟨hb1, hb2⟩ := hb
    rw [hsplit]
    have k1 : (if M.αp1 ≤ a + 1 ∧ M.β ≤ b then
        ((a + 1 - M.αp1 : ℕ) : ℤ) * P (a + 1 - M.αp1) (b - M.β) else 0) = 0 := by
      by_cases hc : M.αp1 ≤ a + 1 ∧ M.β ≤ b
      · rw [if_pos hc, hP (a + 1 - M.αp1) (b - M.β) (by omega), mul_zero]
      · rw [if_neg hc]
    have k2 : (if M.γ ≤ a ∧ M.δp1 ≤ b + 1 then
        ((b + 1 - M.δp1 : ℕ) : ℤ) * P (a - M.γ) (b + 1 - M.δp1) else 0) = 0 := by
      by_cases hc : M.γ ≤ a ∧ M.δp1 ≤ b + 1
      · rw [if_pos hc, hP (a - M.γ) (b + 1 - M.δp1) (by omega), mul_zero]
      · rw [if_neg hc]
    rw [k1, k2, add_zero]
  have Mass : ∀ (M : UrnMatrix) (s d : ℕ) (P : BivarPoly),
      isBalanced M s → isHomog d P →
      totalMass (d + s) (urnStep M P) = (d : ℤ) * totalMass d P := by
    intro M s d P hb hP
    have hG1 := G M s d P (fun _ => 1) hb hP
    simp only [one_mul, mul_one] at hG1
    simp only [totalMass, hsum]
    rw [hG1, ← Finset.sum_add_distrib, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro a ha
    rw [Finset.mem_range] at ha
    rw [Nat.cast_sub (by omega : a ≤ d)]
    ring
  have Moment : ∀ (M : UrnMatrix) (s d : ℕ) (P : BivarPoly),
      isBalanced M s → isHomog d P →
      redMoment (d + s) (urnStep M P) =
        ((d : Int) + ((M.αp1 : Int) - 1) - (M.γ : Int)) * redMoment d P +
          (M.γ : Int) * (d : Int) * totalMass d P := by
    intro M s d P hb hP
    simp only [redMoment, totalMass, hsum]
    rw [G M s d P (fun A => (A : ℤ)) hb hP]
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro a ha
    rw [Finset.mem_range] at ha
    have x1 : ((d - a : ℕ) : ℤ) = (d : ℤ) - a := by omega
    have x2 : ((a + M.γ : ℕ) : ℤ) = (a : ℤ) + M.γ := by omega
    have x3 : (a : ℤ) * ((a + M.αp1 - 1 : ℕ) : ℤ) = (a : ℤ) * ((a : ℤ) + M.αp1 - 1) := by
      rcases Nat.eq_zero_or_pos a with h0 | h0
      · rw [h0]
        simp
      · have : ((a + M.αp1 - 1 : ℕ) : ℤ) = (a : ℤ) + M.αp1 - 1 := by omega
        rw [this]
    rw [x1, x2]
    linear_combination P a (d - a) * x3
  have hinit1 : ∀ a0 b0 : ℕ,
      ∑ a ∈ Finset.range (a0 + b0 + 1), initUrn a0 b0 a (a0 + b0 - a) = 1 := by
    intro a0 b0
    rw [Finset.sum_eq_single a0]
    · simp [initUrn]
    · intro b _ hb
      simp [initUrn, hb]
    · intro h
      exact absurd (Finset.mem_range.mpr (by omega)) h
  have hinitR : ∀ a0 b0 : ℕ,
      ∑ a ∈ Finset.range (a0 + b0 + 1), (a : ℤ) * initUrn a0 b0 a (a0 + b0 - a) = a0 := by
    intro a0 b0
    rw [Finset.sum_eq_single a0]
    · simp [initUrn]
    · intro b _ hb
      simp [initUrn, hb]
    · intro h
      exact absurd (Finset.mem_range.mpr (by omega)) h
  have P1 : ∀ (M : UrnMatrix) (s a0 b0 n : ℕ), isBalanced M s →
      isHomog (a0 + b0 + n * s) (urnHist M a0 b0 n) ∧
      totalMass (a0 + b0 + n * s) (urnHist M a0 b0 n) = risingStep (a0 + b0) s n := by
    intro M s a0 b0 n hb
    induction n with
    | zero =>
      refine ⟨?_, ?_⟩
      · intro a b hab
        show (if a = a0 ∧ b = b0 then (1 : ℤ) else 0) = 0
        rw [if_neg (by omega)]
      · show totalMass (a0 + b0 + 0 * s) (initUrn a0 b0) = 1
        rw [Nat.zero_mul, Nat.add_zero]
        simp only [totalMass, hsum]
        exact hinit1 a0 b0
    | succ n ih =>
      obtain ⟨h1, h2⟩ := ih
      have e : a0 + b0 + (n + 1) * s = (a0 + b0 + n * s) + s := by ring
      rw [e]
      refine ⟨Hom M s _ _ hb h1, ?_⟩
      show totalMass (a0 + b0 + n * s + s) (urnStep M (urnHist M a0 b0 n)) =
        risingStep (a0 + b0) s (n + 1)
      rw [Mass M s _ _ hb h1, h2]
      rfl
  -- binomials and rising factorials
  have B0 : ∀ n, binom n 0 = 1 := fun n => by cases n <;> rfl
  have Bs : ∀ n k, binom (n + 1) (k + 1) = binom n k + binom n (k + 1) := fun _ _ => rfl
  have R0 : ∀ t, risingStep t 1 0 = 1 := fun _ => rfl
  have Rs : ∀ t k, risingStep t 1 (k + 1) = ((t + k * 1 : ℕ) : ℤ) * risingStep t 1 k :=
    fun _ _ => rfl
  have hb0 : ∀ n k, n < k → binom n k = 0 := by
    intro n
    induction n with
    | zero =>
      intro k hk
      obtain ⟨k, rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
      rfl
    | succ n ih =>
      intro k hk
      obtain ⟨k, rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
      rw [Bs, ih k (by omega), ih (k + 1) (by omega), add_zero]
  have hbnn : ∀ n, binom n n = 1 := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih => rw [Bs, ih, hb0 n (n + 1) (by omega), add_zero]
  have hBc : ∀ n k, binom n k = (Nat.choose n k : ℤ) := by
    intro n
    induction n with
    | zero =>
      intro k
      cases k <;> rfl
    | succ n ih =>
      intro k
      cases k with
      | zero => rfl
      | succ k => rw [Bs, ih, ih, Nat.choose_succ_succ, Nat.cast_add]
  have hRf : ∀ k, risingStep 1 1 k = (k.factorial : ℤ) := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih => rw [Rs, ih, Nat.factorial_succ, Nat.cast_mul, show 1 + k * 1 = k + 1 by ring]
  -- Polya urn
  have P3 : ∀ (a0 b0 n k : ℕ), k ≤ n →
      urnHist polyaUrn a0 b0 n (a0 + k) (b0 + (n - k)) =
        binom n k * risingStep a0 1 k * risingStep b0 1 (n - k) := by
    intro a0 b0 n
    have hPstep : ∀ m A B, urnHist polyaUrn a0 b0 (m + 1) A B =
        ((A - 1 : ℕ) : ℤ) * urnHist polyaUrn a0 b0 m (A - 1) B +
          ((B - 1 : ℕ) : ℤ) * urnHist polyaUrn a0 b0 m A (B - 1) := by
      intro m A B
      show (if 2 ≤ A + 1 ∧ 0 ≤ B then
          ((A + 1 - 2 : ℕ) : ℤ) * urnHist polyaUrn a0 b0 m (A + 1 - 2) (B - 0) else 0) +
        (if 0 ≤ A ∧ 2 ≤ B + 1 then
          ((B + 1 - 2 : ℕ) : ℤ) * urnHist polyaUrn a0 b0 m (A - 0) (B + 1 - 2) else 0) = _
      have e1 : A + 1 - 2 = A - 1 := by omega
      have e2 : B + 1 - 2 = B - 1 := by omega
      rw [e1, e2, Nat.sub_zero, Nat.sub_zero]
      congr 1
      · by_cases c : 2 ≤ A + 1 ∧ 0 ≤ B
        · rw [if_pos c]
        · rw [if_neg c, show A - 1 = 0 by omega, Nat.cast_zero, zero_mul]
      · by_cases c : 0 ≤ A ∧ 2 ≤ B + 1
        · rw [if_pos c]
        · rw [if_neg c, show B - 1 = 0 by omega, Nat.cast_zero, zero_mul]
    have Z : ∀ m a b, a < a0 ∨ b < b0 → urnHist polyaUrn a0 b0 m a b = 0 := by
      intro m
      induction m with
      | zero =>
        intro a b h
        show (if a = a0 ∧ b = b0 then (1 : ℤ) else 0) = 0
        rw [if_neg (by omega)]
      | succ m ih =>
        intro a b h
        rw [hPstep, ih (a - 1) b (by omega), ih a (b - 1) (by omega), mul_zero, mul_zero,
          add_zero]
    induction n with
    | zero =>
      intro k hk
      obtain rfl : k = 0 := by omega
      show (if a0 + 0 = a0 ∧ b0 + (0 - 0) = b0 then (1 : ℤ) else 0) =
        binom 0 0 * risingStep a0 1 0 * risingStep b0 1 (0 - 0)
      rw [if_pos (by omega)]
      rfl
    | succ n ih =>
      intro k hk
      rw [hPstep]
      rcases (by omega : k = 0 ∨ k = n + 1 ∨ (1 ≤ k ∧ k ≤ n)) with rfl | rfl | ⟨hk1, hk2⟩
      · have T1 : ((a0 + 0 - 1 : ℕ) : ℤ) *
            urnHist polyaUrn a0 b0 n (a0 + 0 - 1) (b0 + (n + 1 - 0)) = 0 := by
          rcases Nat.eq_zero_or_pos a0 with h | h
          · rw [h]
            simp
          · rw [Z n (a0 + 0 - 1) (b0 + (n + 1 - 0)) (Or.inl (by omega)), mul_zero]
        have I2 : urnHist polyaUrn a0 b0 n (a0 + 0) (b0 + (n + 1 - 0) - 1) =
            binom n 0 * risingStep a0 1 0 * risingStep b0 1 (n - 0) := by
          rw [show b0 + (n + 1 - 0) - 1 = b0 + (n - 0) by omega]
          exact ih 0 (by omega)
        rw [T1, I2, zero_add, Nat.sub_zero, Nat.sub_zero, B0, B0, R0, Rs]
        have c : ((b0 + (n + 1) - 1 : ℕ) : ℤ) = ((b0 + n * 1 : ℕ) : ℤ) := by omega
        rw [c]
        ring
      · have T2 : ((b0 + (n + 1 - (n + 1)) - 1 : ℕ) : ℤ) *
            urnHist polyaUrn a0 b0 n (a0 + (n + 1)) (b0 + (n + 1 - (n + 1)) - 1) = 0 := by
          rcases Nat.eq_zero_or_pos b0 with h | h
          · rw [h]
            simp
          · rw [Z n (a0 + (n + 1)) (b0 + (n + 1 - (n + 1)) - 1) (Or.inr (by omega)), mul_zero]
        have I1 : urnHist polyaUrn a0 b0 n (a0 + (n + 1) - 1) (b0 + (n + 1 - (n + 1))) =
            binom n n * risingStep a0 1 n * risingStep b0 1 (n - n) := by
          rw [show a0 + (n + 1) - 1 = a0 + n by omega,
            show b0 + (n + 1 - (n + 1)) = b0 + (n - n) by omega]
          exact ih n le_rfl
        rw [T2, I1, add_zero, hbnn, hbnn, Nat.sub_self, Nat.sub_self, R0, Rs]
        have c : ((a0 + (n + 1) - 1 : ℕ) : ℤ) = ((a0 + n * 1 : ℕ) : ℤ) := by omega
        rw [c]
        ring
      · obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
        obtain ⟨m, hm⟩ : ∃ m, n - j = m + 1 := ⟨n - j - 1, by omega⟩
        have I1 : urnHist polyaUrn a0 b0 n (a0 + (j + 1) - 1) (b0 + (n + 1 - (j + 1))) =
            binom n j * risingStep a0 1 j * risingStep b0 1 (m + 1) := by
          rw [show a0 + (j + 1) - 1 = a0 + j by omega,
            show b0 + (n + 1 - (j + 1)) = b0 + (n - j) by omega, ← hm]
          exact ih j (by omega)
        have I2 : urnHist polyaUrn a0 b0 n (a0 + (j + 1)) (b0 + (n + 1 - (j + 1)) - 1) =
            binom n (j + 1) * risingStep a0 1 (j + 1) * risingStep b0 1 m := by
          rw [show b0 + (n + 1 - (j + 1)) - 1 = b0 + (n - (j + 1)) by omega,
            show m = n - (j + 1) by omega]
          exact ih (j + 1) (by omega)
        rw [I1, I2, show n + 1 - (j + 1) = m + 1 by omega, Bs, Rs, Rs]
        have c1 : ((a0 + (j + 1) - 1 : ℕ) : ℤ) = ((a0 + j * 1 : ℕ) : ℤ) := by omega
        have c2 : ((b0 + (m + 1) - 1 : ℕ) : ℤ) = ((b0 + m * 1 : ℕ) : ℤ) := by omega
        rw [c1, c2]
        ring
  have P3b : ∀ (n k : ℕ), k ≤ n →
      urnHist polyaUrn 1 1 n (1 + k) (1 + (n - k)) = risingStep 1 1 n := by
    intro n k hk
    rw [P3 1 1 n k hk, hBc, hRf, hRf, hRf]
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial hk
  -- Ehrenfest urn
  have PE : ∀ (a0 b0 n : ℕ),
      let d := a0 + b0
      let P := urnHist ehrenfestUrn a0 b0 n
      totalMass d P = (d : Int) ^ n ∧
      2 * redMoment d P - (d : Int) * totalMass d P =
        ((d : Int) - 2) ^ n * (2 * (a0 : Int) - (d : Int)) := by
    intro a0 b0 n
    show totalMass (a0 + b0) (urnHist ehrenfestUrn a0 b0 n) = ((a0 + b0 : ℕ) : ℤ) ^ n ∧
      2 * redMoment (a0 + b0) (urnHist ehrenfestUrn a0 b0 n) -
        ((a0 + b0 : ℕ) : ℤ) * totalMass (a0 + b0) (urnHist ehrenfestUrn a0 b0 n) =
        (((a0 + b0 : ℕ) : ℤ) - 2) ^ n * (2 * (a0 : ℤ) - ((a0 + b0 : ℕ) : ℤ))
    have hbE : isBalanced ehrenfestUrn 0 := ⟨rfl, rfl⟩
    have hE1 : ((ehrenfestUrn.αp1 : ℕ) : ℤ) = 0 := rfl
    have hE2 : ((ehrenfestUrn.γ : ℕ) : ℤ) = 1 := rfl
    induction n with
    | zero =>
      have t0 : totalMass (a0 + b0) (urnHist ehrenfestUrn a0 b0 0) = 1 := by
        simp only [totalMass, hsum]
        exact hinit1 a0 b0
      have r0 : redMoment (a0 + b0) (urnHist ehrenfestUrn a0 b0 0) = a0 := by
        simp only [redMoment, hsum]
        exact hinitR a0 b0
      rw [t0, r0]
      constructor
      · rw [pow_zero]
      · ring
    | succ n ih =>
      obtain ⟨ihT, ihR⟩ := ih
      have hH : isHomog (a0 + b0) (urnHist ehrenfestUrn a0 b0 n) := by
        have := (P1 ehrenfestUrn 0 a0 b0 n hbE).1
        rwa [Nat.mul_zero, Nat.add_zero] at this
      have m := Mass ehrenfestUrn 0 (a0 + b0) _ hbE hH
      have r := Moment ehrenfestUrn 0 (a0 + b0) _ hbE hH
      rw [Nat.add_zero] at m r
      rw [hE1, hE2] at r
      show totalMass (a0 + b0) (urnStep ehrenfestUrn (urnHist ehrenfestUrn a0 b0 n)) = _ ∧
        2 * redMoment (a0 + b0) (urnStep ehrenfestUrn (urnHist ehrenfestUrn a0 b0 n)) -
          _ * totalMass (a0 + b0) (urnStep ehrenfestUrn (urnHist ehrenfestUrn a0 b0 n)) = _
      rw [m, r]
      constructor
      · rw [ihT]
        ring
      · linear_combination (((a0 + b0 : ℕ) : ℤ) - 2) * ihR
  exact ⟨P1, Moment, P3, P3b, PE, by decide +kernel⟩
