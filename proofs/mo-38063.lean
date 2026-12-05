import OMAStatements.S_mo_38063
import Mathlib

/-!
Base 5 uniqueness: if digits in [-4, 4] times powers of 5 plus K * 5^m vanish, everything is zero.
Forward: t = 1, y i = [b i], x i = 1 - 2 y i. Backward: the base 5 digits x i + 2 y i - t vanish,
so t = 0 is impossible and for t = 1 or t = -1 the y i give the subset.
-/

theorem OMA.solution : type_of% @OMA.S_mo_38063.main := by
  have key : ∀ (m : ℕ) (c : Fin m → ℤ) (K : ℤ), (∀ i, -4 ≤ c i ∧ c i ≤ 4) →
      (∑ i, c i * (5 : ℤ)^i.val) + K * 5^m = 0 → (∀ i, c i = 0) ∧ K = 0 := by
    intro m
    induction m with
    | zero =>
      intro c K _ h
      simp at h
      exact ⟨fun i => i.elim0, h⟩
    | succ m ih =>
      intro c K hc h
      rw [Fin.sum_univ_succ] at h
      have e : ∑ i : Fin m, c i.succ * (5:ℤ)^(i.succ.val)
          = 5 * ∑ i : Fin m, c i.succ * (5:ℤ)^i.val := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ => by rw [Fin.val_succ]; ring
      rw [e] at h
      simp only [Fin.val_zero, pow_zero, mul_one] at h
      obtain ⟨S, hS⟩ : ∃ S, S = ∑ i : Fin m, c i.succ * (5:ℤ)^i.val + K * 5^m := ⟨_, rfl⟩
      have h0 : c 0 + 5 * S = 0 := by rw [hS]; linear_combination h
      have hc0 := hc 0
      have hS0 : S = 0 := by omega
      have c00 : c 0 = 0 := by omega
      obtain ⟨h1, h2⟩ := ih (fun i => c i.succ) K (fun i => hc i.succ) (by
        show ∑ i : Fin m, c i.succ * (5:ℤ)^i.val + K * 5^m = 0
        rw [← hS]; exact hS0)
      refine ⟨fun i => ?_, h2⟩
      cases i using Fin.cases with
      | zero => exact c00
      | succ j => exact h1 j
  intro n a T
  constructor
  · rintro ⟨b, hb⟩
    refine ⟨1, fun i => if b i then -1 else 1, fun i => if b i then 1 else 0, by norm_num,
      fun i => ?_, Or.inl one_ne_zero, ?_⟩
    · by_cases hbi : b i <;> simp [hbi]
    · have h1 : ∀ i, (if b i then (-1:ℤ) else 1) * (5:ℤ)^i.val
          + (if b i then (1:ℤ) else 0) * (2 * (5:ℤ)^i.val + a i * 5^n)
          = 5^i.val + (if b i then a i else 0) * 5^n := by
        intro i
        by_cases hbi : b i
        · rw [if_pos hbi, if_pos hbi, if_pos hbi]; ring
        · rw [if_neg hbi, if_neg hbi, if_neg hbi]; ring
      have h2 : ∑ i, (if b i then (-1:ℤ) else 1) * (5:ℤ)^i.val
          + ∑ i, (if b i then (1:ℤ) else 0) * (2 * (5:ℤ)^i.val + a i * 5^n)
          = ∑ i : Fin n, (5:ℤ)^i.val + T * 5^n := by
        rw [← Finset.sum_add_distrib, Finset.sum_congr rfl fun i _ => h1 i,
          Finset.sum_add_distrib, ← Finset.sum_mul, hb]
      linear_combination h2
  · rintro ⟨t, x, y, ht, hb, hnz, heq⟩
    have e1 : ∑ i : Fin n, (x i + 2 * y i - t) * (5:ℤ)^i.val
        = ∑ i, x i * (5:ℤ)^i.val + 2 * ∑ i, y i * (5:ℤ)^i.val - t * ∑ i : Fin n, (5:ℤ)^i.val := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun i _ => by ring
    have e2 : ∑ i, y i * (2 * (5 : ℤ)^i.val + a i * 5^n)
        = 2 * ∑ i, y i * (5:ℤ)^i.val + (∑ i, y i * a i) * 5^n := by
      rw [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ => by ring
    obtain ⟨hc, hK⟩ := key n (fun i => x i + 2 * y i - t) (∑ i, y i * a i - t * T)
      (fun i => by
        show -4 ≤ x i + 2 * y i - t ∧ x i + 2 * y i - t ≤ 4
        have := hb i
        omega) (by
        show ∑ i : Fin n, (x i + 2 * y i - t) * (5:ℤ)^i.val + (∑ i, y i * a i - t * T) * 5^n = 0
        linear_combination e1 + heq - e2)
    have hc' : ∀ i, x i + 2 * y i - t = 0 := fun i => hc i
    obtain rfl | rfl | rfl : t = -1 ∨ t = 0 ∨ t = 1 := by omega
    · refine ⟨fun i => decide (y i = -1), ?_⟩
      show ∑ i, (if decide (y i = -1) then a i else 0) = T
      have hy : ∀ i, (if decide (y i = -1) then a i else 0) = -(y i * a i) := by
        intro i
        have h1 := hc' i
        have h2 := hb i
        rcases (by omega : y i = 0 ∨ y i = -1) with h | h <;> simp [h]
      rw [Finset.sum_congr rfl fun i _ => hy i, Finset.sum_neg_distrib]
      linarith
    · exfalso
      rcases hnz with h | ⟨i, hi⟩
      · exact h rfl
      · have h1 := hc' i
        have h2 := hb i
        omega
    · refine ⟨fun i => decide (y i = 1), ?_⟩
      show ∑ i, (if decide (y i = 1) then a i else 0) = T
      have hy : ∀ i, (if decide (y i = 1) then a i else 0) = y i * a i := by
        intro i
        have h1 := hc' i
        have h2 := hb i
        rcases (by omega : y i = 0 ∨ y i = 1) with h | h <;> simp [h]
      rw [Finset.sum_congr rfl fun i _ => hy i]
      linarith
