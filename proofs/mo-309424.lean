import OMAStatements.S_mo_309424
import Mathlib

/-!
Chi-square: each term (p - q)^2 / q equals the squared difference of the embedded coordinates
sqrt q * (p / q) and sqrt q * 1. The sum vanishes iff p = q on the support of q, which forces
independence p i j = r i * c j (off the support, a zero margin kills p i j). Bounds come from
comparing the denominators termwise.
-/

theorem OMA.solution : type_of% @OMA.S_mo_309424.main := by
  intro I J _ _ p hp ht r c q S chi embed
  have hr : ∀ i, 0 ≤ r i := fun i => Finset.sum_nonneg fun j _ => hp i j
  have hc : ∀ j, 0 ≤ c j := fun j => Finset.sum_nonneg fun i _ => hp i j
  have hcsum : ∑ j, c j = 1 := ht
  have hrsum : ∑ i, r i = 1 := Finset.sum_comm.trans ht
  have hqpos : ∀ a : S, 0 < q a.val := fun a => a.2
  have hchi0 : chi = 0 ↔ ∀ a : S, p a.val.1 a.val.2 = q a.val := by
    refine Iff.trans (Finset.sum_eq_zero_iff_of_nonneg
      fun a _ => div_nonneg (sq_nonneg _) (hqpos a).le) ?_
    refine ⟨fun h a => ?_, fun h a _ => ?_⟩
    · have h2 := h a (Finset.mem_univ a)
      rw [div_eq_zero_iff, pow_eq_zero_iff two_ne_zero, sub_eq_zero] at h2
      exact h2.resolve_right (hqpos a).ne'
    · rw [h a, sub_self, zero_pow two_ne_zero, zero_div]
  have hB : chi = 0 ↔ ∀ i j, p i j = r i * c j := by
    rw [hchi0]
    constructor
    · intro h i j
      by_cases hij : 0 < r i * c j
      · exact h ⟨(i, j), hij⟩
      · have h0 : r i * c j = 0 := le_antisymm (not_lt.mp hij) (mul_nonneg (hr i) (hc j))
        rw [h0]
        rcases mul_eq_zero.mp h0 with h1 | h1
        · exact (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => hp i j)).mp h1 j (Finset.mem_univ j)
        · exact (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => hp i j)).mp h1 i (Finset.mem_univ i)
    · intro h a
      exact h a.val.1 a.val.2
  refine ⟨?_, hB, ?_, ?_⟩
  · rw [EuclideanSpace.dist_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
    refine Finset.sum_congr rfl fun a _ => ?_
    have hq := hqpos a
    rw [Real.dist_eq, sq_abs]
    show _ = (Real.sqrt (q a.val) * (p a.val.1 a.val.2 / q a.val) - Real.sqrt (q a.val) * 1) ^ 2
    rw [← mul_sub, mul_pow, Real.sq_sqrt hq.le, div_sub_one hq.ne', div_pow, ← mul_div_assoc,
      pow_two (q a.val), mul_div_mul_left _ _ hq.ne']
  · constructor
    · intro h
      refine ⟨r, hr, hrsum, fun i j => ?_⟩
      rw [hB.mp h i j, mul_comm]
    · rintro ⟨v, -, -, hpv⟩
      apply hB.mpr
      have hrv : ∀ i, r i = v i := fun i =>
        calc ∑ j, p i j = ∑ j, c j * v i := Finset.sum_congr rfl fun j _ => hpv i j
          _ = v i := by rw [← Finset.sum_mul, hcsum, one_mul]
      intro i j
      rw [hpv i j, hrv i, mul_comm]
  · intro l u hl _ hb
    constructor
    · rw [Finset.sum_div]
      exact Finset.sum_le_sum fun a _ => div_le_div_of_nonneg_left (sq_nonneg _) (hqpos a) (hb a).2
    · rw [Finset.sum_div]
      exact Finset.sum_le_sum fun a _ => div_le_div_of_nonneg_left (sq_nonneg _) hl (hb a).1
