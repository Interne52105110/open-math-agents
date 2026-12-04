import OMAStatements.S_mo_283730
import Mathlib

/-!
First part: if the old optimum `p` violates the new inequality and `x` is feasible, the point
`z = (1 - t) x + t p` with `t = (b - a x) / (a p - a x)` lies on the new hyperplane, stays in the
convex set, and has `c z - c x = t (c p - c x) ≥ 0`.
Second part: an explicit example in the unit square, checked by direct computation; the feasible
point `(1, 0)` beats the projection `(1/2, 1/2)`.
-/

theorem OMA.solution : type_of% @OMA.S_mo_283730.main := by
  refine ⟨?_, ?_⟩
  · intro E _ _ S hS c a b p hp hopt
    refine ⟨fun _ x hx _ => hopt x hx, fun hbp x hx hax => ?_⟩
    have hD : 0 < a p - a x := by linarith
    obtain ⟨t, ht⟩ : ∃ t : ℝ, t = (b - a x) / (a p - a x) := ⟨_, rfl⟩
    have ht0 : 0 ≤ t := by
      rw [ht]
      exact div_nonneg (by linarith) hD.le
    have ht1 : t ≤ 1 := by
      rw [ht]
      exact (div_le_one hD).2 (by linarith)
    have hmul : t * (a p - a x) = b - a x := by
      rw [ht]
      exact div_mul_cancel₀ _ hD.ne'
    refine ⟨t, ht0, ht1, ?_⟩
    show (1 - t) • x + t • p ∈ S ∧ a ((1 - t) • x + t • p) = b ∧ c x ≤ c ((1 - t) • x + t • p)
    refine ⟨hS hx hp (by linarith) ht0 (by ring), ?_, ?_⟩
    · rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
      linear_combination hmul
    · rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
      nlinarith [mul_nonneg ht0 (sub_nonneg.2 (hopt x hx))]
  · intro S c a p q d
    have hS : ∀ x : ℝ × ℝ, x ∈ S ↔ (0 ≤ x.1 ∧ x.1 ≤ 1 ∧ 0 ≤ x.2 ∧ x.2 ≤ 1) := fun x => Iff.rfl
    have hc : ∀ x : ℝ × ℝ, c x = 2 * x.1 + x.2 := fun x => rfl
    have ha : ∀ x : ℝ × ℝ, a x = x.1 + x.2 := fun x => rfl
    have hd : ∀ x : ℝ × ℝ, d x = (x.1 - 1) ^ 2 + (x.2 - 1) ^ 2 := fun x => rfl
    have hp1 : p.1 = 1 := rfl
    have hp2 : p.2 = 1 := rfl
    have hq1 : q.1 = 1 / 2 := rfl
    have hq2 : q.2 = 1 / 2 := rfl
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hS, hp1, hp2]
      norm_num
    · intro x hx
      rw [hS] at hx
      rw [hc, hc, hp1, hp2]
      linarith [hx.1, hx.2.1, hx.2.2.1, hx.2.2.2]
    · rw [ha, hp1, hp2]
      norm_num
    · rw [hS, hq1, hq2]
      norm_num
    · rw [ha, hq1, hq2]
      norm_num
    · intro x hx
      rw [ha] at hx
      rw [hd, hd, hq1, hq2]
      nlinarith [sq_nonneg (x.1 - x.2), sq_nonneg (x.1 + x.2 - 1)]
    · refine ⟨(1, 0), ?_, ?_, ?_⟩
      · rw [hS]
        norm_num
      · rw [ha]
        norm_num
      · rw [hc, hc, hq1, hq2]
        norm_num
