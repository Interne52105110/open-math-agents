import OMAStatements.S_mo_22697
import Mathlib

/-!
Restrict the convolution inequality to points on one coordinate axis: for x = b e, y = 0 and any
finite set T of integers m with 0 <= m <= b, the terms z = m e give
sum over T of g (b - m) g (m) <= K g (b), all other terms being positive.
With b = 2 and T = {0, 1, 2} this gives 2 g(0) g(2) + g(1)^2 <= K g(2), hence 2 g(0) < K;
with b = n + 1 and T = {n} it gives g(1) g(n) <= K g(n + 1). With b = n + 2 and T = {0, ..., n + 2}
it gives the convolution recursion sum g(i + 1) g(n - i + 1) <= (K - 2 g(0)) g(n + 2), and the
Catalan bound follows by strong induction from the Catalan recursion.
-/

open scoped NNReal in
open OMA.S_mo_22697 in
theorem OMA.solution : type_of% @OMA.S_mo_22697.main := by
  intro d hd g K hg hK0 _ hsum hK
  obtain ⟨i0⟩ : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  have hnorm : ∀ c : ℤ, latticeNorm (Pi.single i0 c : Fin d → ℤ) = c.natAbs := by
    intro c
    show ∑ i, ((Pi.single i0 c : Fin d → ℤ) i).natAbs = c.natAbs
    rw [Finset.sum_eq_single i0]
    · rw [Pi.single_eq_same]
    · intro j _ hj
      simp [Pi.single_eq_of_ne hj]
    · intro h
      exact absurd (Finset.mem_univ i0) h
  have hLem : ∀ (b : ℕ) (T : Finset ℕ), (∀ m ∈ T, m ≤ b) →
      ∑ m ∈ T, g ((b - m : ℕ) : ℝ≥0) * g ((m : ℕ) : ℝ≥0) ≤ K * g ((b : ℕ) : ℝ≥0) := by
    intro b T hT
    have h1 := (hsum (Pi.single i0 (b : ℤ)) 0).sum_le_tsum
      (T.image (fun m : ℕ => (Pi.single i0 (m : ℤ) : Fin d → ℤ)))
      (fun z _ => (mul_pos (hg _) (hg _)).le)
    have h2 := hK (Pi.single i0 (b : ℤ)) 0
    have hinj : Set.InjOn (fun m : ℕ => (Pi.single i0 (m : ℤ) : Fin d → ℤ)) (T : Set ℕ) :=
      fun x _ y _ h => Nat.cast_injective (Pi.single_injective i0 h)
    rw [Finset.sum_image hinj] at h1
    have h3 : ∑ m ∈ T, g ((b - m : ℕ) : ℝ≥0) * g ((m : ℕ) : ℝ≥0) =
        ∑ m ∈ T, g (latticeNorm ((Pi.single i0 (b : ℤ) : Fin d → ℤ) - Pi.single i0 (m : ℤ))) *
          g (latticeNorm ((Pi.single i0 (m : ℤ) : Fin d → ℤ) - 0)) := by
      refine Finset.sum_congr rfl (fun m hm => ?_)
      rw [← Pi.single_sub, hnorm, sub_zero, hnorm, ← Nat.cast_sub (hT m hm),
        Int.natAbs_natCast, Int.natAbs_natCast]
    have h4 : K * g (latticeNorm ((Pi.single i0 (b : ℤ) : Fin d → ℤ) - 0)) =
        K * g ((b : ℕ) : ℝ≥0) := by
      rw [sub_zero, hnorm, Int.natAbs_natCast]
    exact h3.le.trans (h1.trans (h2.trans h4.le))
  have hg0 : 0 < g 0 := hg 0
  have hg1 : 0 < g 1 := hg 1
  have hg2 : 0 < g 2 := hg 2
  have h012 : g 2 * g 0 + g 1 * g 1 + g 0 * g 2 ≤ K * g 2 := by
    have h := hLem 2 (Finset.range 3) (by
      intro m hm
      have hm' := Finset.mem_range.mp hm
      omega)
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.reduceSub,
      Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat] at h
    linarith
  have hM : 0 < K - 2 * g 0 := by
    by_contra hcon
    have hle : K ≤ 2 * g 0 := by linarith [not_lt.mp hcon]
    have h5 := mul_le_mul_of_nonneg_right hle hg2.le
    have h6 := mul_pos hg1 hg1
    linarith
  have key : ∀ n : ℕ, (catalan n : ℝ) * g 1 ^ (n + 1) ≤
      g ((n + 1 : ℕ) : ℝ≥0) * (K - 2 * g 0) ^ n := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      cases n with
      | zero => simp
      | succ n =>
        show (catalan (n + 1) : ℝ) * g 1 ^ (n + 2) ≤
          g ((n + 2 : ℕ) : ℝ≥0) * (K - 2 * g 0) ^ (n + 1)
        have hL := hLem (n + 2) (Finset.range (n + 3)) (by
          intro m hm
          have hm' := Finset.mem_range.mp hm
          omega)
        rw [Finset.sum_range_succ, Finset.sum_range_succ', Nat.sub_zero, Nat.sub_self,
          Nat.cast_zero] at hL
        have hmid : ∀ i ∈ Finset.range (n + 1),
            (catalan i : ℝ) * (catalan (n - i) : ℝ) * g 1 ^ (n + 2) ≤
              g ((n + 2 - (i + 1) : ℕ) : ℝ≥0) * g ((i + 1 : ℕ) : ℝ≥0) * (K - 2 * g 0) ^ n := by
          intro i hi
          have hi' : i < n + 1 := Finset.mem_range.mp hi
          have h1 := ih i (by omega)
          have h2 := ih (n - i) (by omega)
          have e1 : n + 2 - (i + 1) = n - i + 1 := by omega
          have e2 : g 1 ^ (n + 2) = g 1 ^ (i + 1) * g 1 ^ (n - i + 1) := by
            rw [← pow_add]
            congr 1
            omega
          have e3 : (K - 2 * g 0) ^ n = (K - 2 * g 0) ^ i * (K - 2 * g 0) ^ (n - i) := by
            rw [← pow_add]
            congr 1
            omega
          rw [e1, e2, e3]
          have h3 := mul_le_mul h1 h2
            (mul_nonneg (Nat.cast_nonneg _) (pow_pos hg1 _).le)
            (mul_pos (hg _) (pow_pos hM _)).le
          exact le_trans (le_of_eq (by ring)) (le_trans h3 (le_of_eq (by ring)))
        have hs : (∑ i ∈ Finset.range (n + 1), (catalan i : ℝ) * (catalan (n - i) : ℝ)) *
            g 1 ^ (n + 2) ≤
            (∑ i ∈ Finset.range (n + 1),
              g ((n + 2 - (i + 1) : ℕ) : ℝ≥0) * g ((i + 1 : ℕ) : ℝ≥0)) * (K - 2 * g 0) ^ n := by
          rw [Finset.sum_mul, Finset.sum_mul]
          exact Finset.sum_le_sum hmid
        have hcat : (catalan (n + 1) : ℝ) =
            ∑ i ∈ Finset.range (n + 1), (catalan i : ℝ) * (catalan (n - i) : ℝ) := by
          rw [catalan_succ n,
            Fin.sum_univ_eq_sum_range (fun i => catalan i * catalan (n - i)) (n + 1)]
          exact (Nat.cast_sum _ _).trans (Finset.sum_congr rfl (fun i _ => Nat.cast_mul _ _))
        have hA : ∑ i ∈ Finset.range (n + 1),
            g ((n + 2 - (i + 1) : ℕ) : ℝ≥0) * g ((i + 1 : ℕ) : ℝ≥0) ≤
              (K - 2 * g 0) * g ((n + 2 : ℕ) : ℝ≥0) := by linarith
        have hB := mul_le_mul_of_nonneg_right hA (pow_pos hM n).le
        have e4 : (K - 2 * g 0) * g ((n + 2 : ℕ) : ℝ≥0) * (K - 2 * g 0) ^ n =
            g ((n + 2 : ℕ) : ℝ≥0) * (K - 2 * g 0) ^ (n + 1) := by ring
        rw [hcat]
        exact (hs.trans hB).trans e4.le
  refine ⟨by linarith, fun n => ?_, fun n => ?_⟩
  · have h := hLem (n + 1) {n} (by
      intro m hm
      rw [Finset.mem_singleton] at hm
      omega)
    rw [Finset.sum_singleton, Nat.add_sub_cancel_left, Nat.cast_one] at h
    rw [div_le_div_iff₀ hK0 (hg _)]
    linarith
  · rw [div_le_iff₀ (pow_pos hM n)]
    exact key n
