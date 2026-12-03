import OMAStatements.S_mo_9311
import Mathlib

/-!
The cardinal property collapses the double sum at grid points; smoothness follows from
smoothness of each product term; on a grid rectangle each univariate factor is a cubic,
and expanding the products gives a bicubic polynomial whose coefficients are sums over
the data.
-/

theorem OMA.solution : type_of% @OMA.S_mo_9311.main := by
  intro m n x y B C data hB hC
  refine ⟨?_, ?_, ?_⟩
  · intro i j
    simp [OMA.S_mo_9311.interpolate, hB.1, hC.1]
  · show ContDiff ℝ 2 (fun z : ℝ × ℝ => ∑ i, ∑ j, data i j * (B i z.1 * C j z.2))
    refine ContDiff.sum fun i _ => ContDiff.sum fun j _ => ?_
    exact contDiff_const.mul (((hB.2 i).1.comp contDiff_fst).mul ((hC.2 j).1.comp contDiff_snd))
  · intro i i' j j' hi hj
    choose a ha using fun k => (hB.2 k).2 i i' hi
    choose b hb using fun l => (hC.2 l).2 j j' hj
    refine ⟨fun r s => ∑ k, ∑ l, data k l * (a k r * b l s), ?_⟩
    intro u hu v hv
    show ∑ k, ∑ l, data k l * (B k u * C l v) = _
    calc ∑ k, ∑ l, data k l * (B k u * C l v)
        = ∑ k, ∑ l, data k l * ((∑ r, a k r * u ^ r.val) * (∑ s, b l s * v ^ s.val)) := by
          refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
          rw [ha k u hu, hb l v hv]
      _ = ∑ k, ∑ l, ∑ r, ∑ s, data k l * (a k r * u ^ r.val * (b l s * v ^ s.val)) := by
          refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
          rw [Finset.sum_mul_sum, Finset.mul_sum]
          exact Finset.sum_congr rfl fun r _ => Finset.mul_sum _ _ _
      _ = ∑ k, ∑ r, ∑ l, ∑ s, data k l * (a k r * u ^ r.val * (b l s * v ^ s.val)) :=
          Finset.sum_congr rfl fun k _ => Finset.sum_comm
      _ = ∑ r, ∑ k, ∑ l, ∑ s, data k l * (a k r * u ^ r.val * (b l s * v ^ s.val)) :=
          Finset.sum_comm
      _ = ∑ r, ∑ k, ∑ s, ∑ l, data k l * (a k r * u ^ r.val * (b l s * v ^ s.val)) :=
          Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun k _ => Finset.sum_comm
      _ = ∑ r, ∑ s, ∑ k, ∑ l, data k l * (a k r * u ^ r.val * (b l s * v ^ s.val)) :=
          Finset.sum_congr rfl fun r _ => Finset.sum_comm
      _ = ∑ r, ∑ s, (∑ k, ∑ l, data k l * (a k r * b l s)) * (u ^ r.val * v ^ s.val) := by
          simp only [Finset.sum_mul]
          refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun s _ =>
            Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
          ring
