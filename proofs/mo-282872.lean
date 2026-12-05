import OMAStatements.S_mo_282872
import Mathlib

/-!
A real symmetric idempotent matrix `P` satisfies `P i i = ∑ k, P i k ^ 2`, hence `0 ≤ P i i ≤ 1`,
and Cauchy-Schwarz gives `P i j ^ 2 ≤ P i i * P j j`. Applying the same to `1 - P` gives the
complementary bound, and the two bounds together give `|P i j| ≤ 1 / 2`. Both matrices of the
statement are symmetric and idempotent by the two orthogonality relations.
-/

theorem OMA.solution : type_of% @OMA.S_mo_282872.main := by
  classical
  intro n χ z hz horth1 horth2 Q
  have core : ∀ P : Matrix (Nat.Partition n) (Nat.Partition n) ℝ, (∀ i j, P i j = P j i) →
      (∀ i j, ∑ k, P i k * P k j = P i j) →
      (∀ i, P i i = ∑ k, P i k ^ 2) ∧ ∀ i j, P i j ^ 2 ≤ P i i * P j j := by
    intro P hs hi
    have hd : ∀ i, P i i = ∑ k, P i k ^ 2 := fun i => by
      rw [← hi i i]
      exact Finset.sum_congr rfl fun k _ => by rw [hs k i, sq]
    refine ⟨hd, fun i j => ?_⟩
    have e : P i j = ∑ k, P i k * P j k := by
      rw [← hi i j]
      exact Finset.sum_congr rfl fun k _ => by rw [hs k j]
    rw [e, hd i, hd j]
    exact Finset.sum_mul_sq_le_sq_mul_sq _ _ _
  have hGL : ∀ P : Matrix (Nat.Partition n) (Nat.Partition n) ℝ, (∀ i j, P i j = P j i) →
      (∀ i j, ∑ k, P i k * P k j = P i j) → OMA.S_mo_282872.ProjectionBounds P := by
    intro P hs hi
    obtain ⟨hd, hcs⟩ := core P hs hi
    have hsQ : ∀ i j, (1 - P) i j = (1 - P) j i := by
      intro i j
      by_cases h : i = j
      · subst h
        rfl
      · rw [Matrix.sub_apply, Matrix.sub_apply, Matrix.one_apply_ne h,
          Matrix.one_apply_ne (Ne.symm h), hs]
    have hPP : P * P = P := Matrix.ext fun i j => by rw [Matrix.mul_apply]; exact hi i j
    have hQQ : (1 - P) * (1 - P) = 1 - P := by
      rw [sub_mul, one_mul, mul_sub, mul_one, hPP, sub_self, sub_zero]
    have hiQ : ∀ i j, ∑ k, (1 - P) i k * (1 - P) k j = (1 - P) i j := fun i j => by
      rw [← Matrix.mul_apply, hQQ]
    obtain ⟨-, hcsQ⟩ := core (1 - P) hsQ hiQ
    have h0 : ∀ i, 0 ≤ P i i := fun i => by
      rw [hd i]
      exact Finset.sum_nonneg fun k _ => sq_nonneg _
    have h1 : ∀ i, P i i ≤ 1 := fun i => by
      have h2 : P i i ^ 2 ≤ P i i :=
        (Finset.single_le_sum (fun k _ => sq_nonneg (P i k)) (Finset.mem_univ i)).trans_eq
          (hd i).symm
      nlinarith [h0 i]
    refine ⟨Matrix.ext fun i j => by rw [Matrix.transpose_apply]; exact hs j i, hPP,
      fun i => ⟨h0 i, h1 i⟩, fun i j hij => ?_⟩
    have ha := hcs i j
    have hb := hcsQ i j
    rw [Matrix.sub_apply, Matrix.sub_apply, Matrix.sub_apply, Matrix.one_apply_ne hij,
      Matrix.one_apply_eq, Matrix.one_apply_eq, zero_sub, neg_sq] at hb
    refine ⟨le_min ha hb, ?_⟩
    have hx : P i j ^ 2 ≤ 1 / 4 := by
      rcases le_total (P i i + P j j) 1 with h | h
      · nlinarith [sq_nonneg (P i i - P j j), mul_nonneg (sub_nonneg.2 h) (add_nonneg (h0 i) (h0 j))]
      · nlinarith [sq_nonneg (P i i - P j j),
          mul_nonneg (sub_nonneg.2 h) (by linarith [h1 i, h1 j] : (0 : ℝ) ≤ 2 - P i i - P j j)]
    nlinarith [abs_nonneg (P i j), sq_abs (P i j)]
  refine ⟨hGL _ ?_ ?_, hGL _ ?_ ?_⟩
  · intro μ ν
    show ∑ c ∈ Q, χ μ c * χ ν c / z c = ∑ c ∈ Q, χ ν c * χ μ c / z c
    exact Finset.sum_congr rfl fun c _ => by ring
  · intro μ ρ
    show ∑ ν, (∑ c ∈ Q, χ μ c * χ ν c / z c) * (∑ d ∈ Q, χ ν d * χ ρ d / z d) =
      ∑ c ∈ Q, χ μ c * χ ρ c / z c
    have key : ∀ c d, ∑ ν, χ μ c * χ ν c / z c * (χ ν d * χ ρ d / z d) =
        χ μ c * χ ρ d / z c / z d * ∑ ν, χ ν c * χ ν d := by
      intro c d
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun ν _ => by ring
    simp_rw [Finset.sum_mul_sum]
    rw [Finset.sum_comm (s := Finset.univ)]
    refine Finset.sum_congr rfl fun c hc => ?_
    rw [Finset.sum_comm (s := Finset.univ), Finset.sum_eq_single c]
    · rw [key, horth1 c c, if_pos rfl]
      exact div_mul_cancel₀ _ (hz c).ne'
    · intro d _ hdc
      rw [key, horth1 c d, if_neg (Ne.symm hdc), mul_zero]
    · intro h
      exact absurd hc h
  · intro c d
    show (∑ μ ∈ Q, χ μ c * χ μ d) / (Real.sqrt (z c) * Real.sqrt (z d)) =
      (∑ μ ∈ Q, χ μ d * χ μ c) / (Real.sqrt (z d) * Real.sqrt (z c))
    rw [mul_comm (Real.sqrt (z c))]
    congr 1
    exact Finset.sum_congr rfl fun μ _ => mul_comm _ _
  · intro c d
    show ∑ e, (∑ μ ∈ Q, χ μ c * χ μ e) / (Real.sqrt (z c) * Real.sqrt (z e)) *
      ((∑ ν ∈ Q, χ ν e * χ ν d) / (Real.sqrt (z e) * Real.sqrt (z d))) =
      (∑ μ ∈ Q, χ μ c * χ μ d) / (Real.sqrt (z c) * Real.sqrt (z d))
    have hsum : ∀ μ ν, ∑ e, χ μ e * χ ν e / (Real.sqrt (z e) * Real.sqrt (z e)) =
        if μ = ν then 1 else 0 := by
      intro μ ν
      rw [← horth2 μ ν]
      exact Finset.sum_congr rfl fun e _ => by rw [Real.mul_self_sqrt (hz e).le]
    have key : ∀ μ ν, ∑ e, χ μ c * χ μ e / (Real.sqrt (z c) * Real.sqrt (z e)) *
        (χ ν e * χ ν d / (Real.sqrt (z e) * Real.sqrt (z d))) =
        χ μ c * χ ν d / (Real.sqrt (z c) * Real.sqrt (z d)) *
          ∑ e, χ μ e * χ ν e / (Real.sqrt (z e) * Real.sqrt (z e)) := by
      intro μ ν
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun e _ => by ring
    simp_rw [Finset.sum_div, Finset.sum_mul_sum]
    rw [Finset.sum_comm (s := Finset.univ)]
    refine Finset.sum_congr rfl fun μ hμ => ?_
    rw [Finset.sum_comm (s := Finset.univ), Finset.sum_eq_single μ]
    · rw [key, hsum, if_pos rfl, mul_one]
    · intro ν _ hne
      rw [key, hsum, if_neg (Ne.symm hne), mul_zero]
    · intro h
      exact absurd hμ h
