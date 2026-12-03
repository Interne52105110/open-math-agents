import OMAStatements.S_mo_382591
import Mathlib

/-!
Multiplying the domination inequality by `x j ≥ 0` and summing over `j` gives
`λ x i ≤ ∑ a, c a i (λ x a)`, so `x i ≤ ∑ a, c a i x a`, a summable bound. Hence `x` is summable
with positive sum `s`, and `x / s` is a positive eigenvector summing to one.
-/

theorem OMA.solution : type_of% @OMA.S_mo_382591.main := by
  intro A ev x hev hx anchors c hc hdom
  obtain ⟨hxpos, hxeig⟩ := hx
  have hbound : ∀ i, x i ≤ ∑ a ∈ anchors, c a i * x a := by
    intro i
    have h1 : HasSum (fun j => ∑ a ∈ anchors, c a i * ((A a j : ℝ) * x j))
        (∑ a ∈ anchors, c a i * (ev * x a)) :=
      hasSum_sum (fun a _ => (hxeig a).mul_left (c a i))
    have h2 : ev * x i ≤ ∑ a ∈ anchors, c a i * (ev * x a) := by
      refine hasSum_le (fun j => ?_) (hxeig i) h1
      calc (A i j : ℝ) * x j ≤ (∑ a ∈ anchors, c a i * (A a j : ℝ)) * x j :=
            mul_le_mul_of_nonneg_right (hdom i j) (hxpos j).le
        _ = ∑ a ∈ anchors, c a i * ((A a j : ℝ) * x j) := by
            rw [Finset.sum_mul]
            exact Finset.sum_congr rfl (fun a _ => by ring)
    have h3 : ∑ a ∈ anchors, c a i * (ev * x a) = ev * ∑ a ∈ anchors, c a i * x a := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl (fun a _ => by ring)
    rw [h3] at h2
    exact le_of_mul_le_mul_left h2 hev
  have hsum : Summable x :=
    Summable.of_nonneg_of_le (fun i => (hxpos i).le) hbound
      (summable_sum (fun a ha => ((hc a ha).2).mul_right (x a)))
  have hs : 0 < ∑' i, x i := hsum.tsum_pos (fun i => (hxpos i).le) 0 (hxpos 0)
  refine ⟨fun i => x i / ∑' i, x i, ⟨fun i => div_pos (hxpos i) hs, fun i => ?_⟩, ?_⟩
  · have e1 : (fun j => (A i j : ℝ) * (x j / ∑' i, x i)) =
        fun j => (A i j : ℝ) * x j / ∑' i, x i :=
      funext fun j => (mul_div_assoc _ _ _).symm
    rw [e1, ← mul_div_assoc]
    exact (hxeig i).div_const _
  · have h := hsum.hasSum.div_const (∑' i, x i)
    rw [div_self hs.ne'] at h
    exact h
