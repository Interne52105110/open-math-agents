import OMAStatements.S_mo_317134
import Mathlib

/-!
If `A` and `B` are disjoint compact sets, the denominator never vanishes, so `F` is the graph of a
continuous function, hence an embedding; its second coordinate is `0` on `A` and `R` on `B`, which
gives the distance bound. Conversely a common point would have second coordinate both `0` and `R`.
-/

theorem OMA.solution : type_of% @OMA.S_mo_317134.main := by
  intro n A B hA hB hAne hBne R hR
  constructor
  · intro hd F
    have hAc := hA.isClosed
    have hBc := hB.isClosed
    have hD : ∀ x, 0 < Metric.infDist x A + Metric.infDist x B := by
      intro x
      by_cases hx : x ∈ A
      · have hxB : x ∉ B := fun hxB => Set.disjoint_left.1 hd hx hxB
        have := (hBc.notMem_iff_infDist_pos hBne).1 hxB
        linarith [Metric.infDist_nonneg (x := x) (s := A)]
      · have := (hAc.notMem_iff_infDist_pos hAne).1 hx
        linarith [Metric.infDist_nonneg (x := x) (s := B)]
    have hcont : Continuous fun x =>
        R * (Metric.infDist x A / (Metric.infDist x A + Metric.infDist x B)) :=
      continuous_const.mul ((Metric.continuous_infDist_pt A).div
        ((Metric.continuous_infDist_pt A).add (Metric.continuous_infDist_pt B))
        (fun x => (hD x).ne'))
    have h1 : ∀ x ∈ A, (F x).2 = 0 := by
      intro x hx
      show R * (Metric.infDist x A / (Metric.infDist x A + Metric.infDist x B)) = 0
      rw [Metric.infDist_zero_of_mem hx, zero_div, mul_zero]
    have h2 : ∀ y ∈ B, (F y).2 = R := by
      intro y hy
      have hpos : 0 < Metric.infDist y A :=
        (hAc.notMem_iff_infDist_pos hAne).1 (fun h => Set.disjoint_left.1 hd h hy)
      show R * (Metric.infDist y A / (Metric.infDist y A + Metric.infDist y B)) = R
      rw [Metric.infDist_zero_of_mem hy, add_zero, div_self hpos.ne', mul_one]
    refine ⟨isEmbedding_graph hcont, h1, h2, ?_⟩
    intro x hx y hy
    have e1 : F x = (x, 0) := Prod.ext rfl (h1 x hx)
    have e2 : F y = (y, R) := Prod.ext rfl (h2 y hy)
    rw [e1, e2, Prod.dist_eq]
    refine le_trans ?_ (le_max_right _ _)
    rw [Real.dist_eq, zero_sub, abs_neg, abs_of_pos hR]
  · intro h
    rw [Set.disjoint_left]
    intro z hzA hzB
    obtain ⟨_, h1, h2, _⟩ := h
    have := (h1 z hzA).symm.trans (h2 z hzB)
    linarith
