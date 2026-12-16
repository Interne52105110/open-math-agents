import OMAStatements.S_mo_380841
import Mathlib

/-!
Read the transform as coefficients of the shifted face polynomial.
For a simplex, multiplication by X minus one gives a geometric sum.
-/
open Polynomial Finset in
open OMA.S_mo_380841 in
theorem OMA.solution : type_of% @OMA.S_mo_380841.main := by
  have B (n k : ℕ) : binom n k = n.choose k := by
    induction n generalizing k with
    | zero => cases k <;> simp [binom]
    | succ n ih => cases k <;> simp [binom, Nat.choose, ih]
  have S (g : ℕ → ℤ) (n : ℕ) : intSum g n = ∑ i ∈ range n, g i := by
    induction n <;> simp_all [intSum, sum_range_succ]
  have P (t : ℤ) (n : ℕ) : intPow t n = t^n := by
    induction n <;> simp_all [intPow,pow_succ]
  have A (n : ℕ) : altOne n = (-1 : ℤ)^n := by
    simp only [altOne, neg_one_pow_eq_ite, Nat.even_iff]
  let F (d : ℕ) (f : ℕ → ℤ) : ℤ[X] :=
    ∑ i ∈ range (d+1), (X + C (-1))^(d-i) * C (f i)
  have coeffF (d : ℕ) (f : ℕ → ℤ) (k : ℕ) (hk : k ≤ d) :
      simplicialH d f k = (F d f).coeff (d-k) := by
    unfold simplicialH F
    rw [S, finsetSum_coeff]
    symm
    rw [← sum_subset (s₁ := range (k+1)) (range_mono (Nat.succ_le_succ hk))]
    · apply sum_congr rfl
      intro i hi
      simp only [mem_range] at hi
      rw [coeff_mul_C, coeff_X_add_C_pow, show d-i-(d-k) = k-i by omega, B, A]
    · intro i hi hn
      simp only [mem_range] at hi hn
      rw [coeff_mul_C, coeff_X_add_C_pow, Nat.choose_eq_zero_of_lt (by omega)]
      simp
  have diag (k b) : IsHodgeTate (diagHodgeProfile k b) := by
    intro p q h
    simp [diagHodgeProfile, show ¬ (p = k ∧ q = k) by omega]
  refine ⟨⟨?_,?_,?_,?_,fun k b => ⟨diag k b, by simp [diagHodgeProfile]⟩⟩,
    ?_,?_,?_,?_,?_,?_,?_⟩
  · intro k H h p q
    by_cases e : p = q
    · exact H.pure_weight _ _ (by omega)
    exact h p q e
  · intro n H J h j p q e
    simp [hodgeAdd,h p q e,j p q e]
  · intro n H h p q e
    cases p <;> cases q
    · rfl
    · rfl
    · rfl
    · exact h _ _ (by omega)
  · intro n H R J e j p q h
    have := (e p q).trans (j p q h)
    omega
  · intro d f t
    unfold simplicialHPoly simplicialFPoly
    rw [S,S]
    simp only [P]
    calc
      _ = ∑ k ∈ range (d+1), (F d f).coeff (d-k) * t^(d-k) := by
        apply sum_congr rfl
        intro k hk
        rw [coeffF d f k (by simp at hk; omega)]
      _ = ∑ j ∈ range (d+1), (F d f).coeff j * t^j := by
        rw [← sum_range_reflect (fun j => (F d f).coeff j * t^j) (d+1)]
        simp
      _ = _ := by
        simp only [F, finsetSum_coeff, sum_mul]
        rw [sum_comm]
        apply sum_congr rfl
        intro i _
        rw [← sum_subset (s₁ := range (d-i+1)) (range_mono (by omega : d-i+1 ≤ d+1))]
        · rw [sub_eq_add_neg t 1, add_pow t (-1), mul_sum]
          apply sum_congr rfl
          intro j _
          rw [coeff_mul_C, coeff_X_add_C_pow]
          ring
        · intro j _ hj
          simp only [mem_range] at hj
          rw [coeff_mul_C, coeff_X_add_C_pow, Nat.choose_eq_zero_of_lt (by omega)]
          simp
  · intro d k hk
    let f : ℕ → ℤ := fun i => binom (d+1) i
    have e : F d f = ∑ i ∈ range (d+1), (X : ℤ[X])^i := by
      apply mul_right_cancel₀ (show (X : ℤ[X]) - 1 ≠ 0 from X_sub_C_ne_zero 1)
      rw [geom_sum_mul]
      have h := add_pow (1 : ℤ[X]) (X - 1) (d+1)
      rw [sum_range_succ, show (1 : ℤ[X]) + (X - 1) = X by ring] at h
      rw [h]
      simp only [one_pow, one_mul, Nat.sub_self, pow_zero, Nat.choose_self, Nat.cast_one,
        add_sub_cancel_right]
      unfold F
      rw [sum_mul]
      apply sum_congr rfl
      intro i hi
      simp only [mem_range] at hi
      rw [show d+1-i = d-i+1 by omega, pow_succ]
      simp [f,B,sub_eq_add_neg]
      ring
    rw [coeffF d f k hk,e,finsetSum_coeff]
    simp [coeff_X_pow, show d-k < d+1 by omega]
  · intro k hk
    interval_cases k <;> decide
  · intro t
    norm_num [intSum,intPow,pyramidIH]
    ring
  · intro k hk
    interval_cases k <;> decide
  · intro t
    norm_num [simplicialHPoly,simplicialH,intSum,intPow,altOne,binom,octahedronF,pyramidIH]
    ring
  · intro k hk
    refine ⟨?_,diag _ _,diag _ _⟩
    intro p q
    interval_cases k <;> norm_num [diagHodgeProfile,simplicialH,intSum,altOne,binom,octahedronF,pyramidIH] <;>
      split <;> decide
