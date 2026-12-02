import OMAStatements.S_mo_289994
import Mathlib

/-!
Each `T x` is a contraction of the complete space `Y`, so it has a unique fixed point `f x`.
On the open set `s = {x | dist y₀ (T x y₀) < (1 - K) r}` this fixed point lies in the closed
ball, by the a priori estimate `dist y₀ (f x) ≤ dist y₀ (T x y₀) / (1 - K)`. Continuity of `f`
follows from `dist (f b) (f a) ≤ dist (T b (f a)) (f a) / (1 - K)` and continuity of `T · (f a)`.
-/

theorem OMA.solution : type_of% @OMA.S_mo_289994.main := by
  intro P Y _ _ _ T x₀ y₀ K r hK hr hfix hLip hcont
  have : Nonempty Y := ⟨y₀⟩
  have hC : ∀ x, ContractingWith K (T x) := fun x => ⟨hK, hLip x⟩
  have hK1 : (0 : ℝ) < 1 - (K : ℝ) := (hC x₀).one_sub_K_pos
  refine ⟨{x | dist y₀ (T x y₀) < (1 - (K : ℝ)) * r}, ?_, ?_, ?_⟩
  · exact isOpen_lt (continuous_const.dist (hcont y₀)) continuous_const
  · show dist y₀ (T x₀ y₀) < (1 - (K : ℝ)) * r
    rw [hfix, dist_self]
    exact mul_pos hK1 hr
  · refine ⟨fun x => ContractingWith.fixedPoint (T x.1) (hC x.1), ?_, ?_⟩
    · rw [continuous_iff_continuousAt]
      intro a
      rw [ContinuousAt, Metric.tendsto_nhds]
      intro ε hε
      have hcz := ((hcont (ContractingWith.fixedPoint (T a.1) (hC a.1))).comp
        continuous_subtype_val).continuousAt (x := a)
      rw [ContinuousAt, Metric.tendsto_nhds] at hcz
      filter_upwards [hcz (ε * (1 - K)) (mul_pos hε hK1)] with b hb
      have h1 := (hC b.1).dist_fixedPoint_le (ContractingWith.fixedPoint (T a.1) (hC a.1))
      have h2 : dist (T b.1 (ContractingWith.fixedPoint (T a.1) (hC a.1)))
          (T a.1 (ContractingWith.fixedPoint (T a.1) (hC a.1))) < ε * (1 - K) := hb
      have hza : T a.1 (ContractingWith.fixedPoint (T a.1) (hC a.1)) =
          ContractingWith.fixedPoint (T a.1) (hC a.1) := (hC a.1).fixedPoint_isFixedPt
      rw [hza] at h2
      show dist (ContractingWith.fixedPoint (T b.1) (hC b.1))
        (ContractingWith.fixedPoint (T a.1) (hC a.1)) < ε
      rw [dist_comm]
      calc _ ≤ _ := h1
        _ < ε := by
          rw [div_lt_iff₀ hK1, dist_comm]
          exact h2
    · intro x y
      have hball : ContractingWith.fixedPoint (T x.1) (hC x.1) ∈ Metric.closedBall y₀ r := by
        rw [Metric.mem_closedBall, dist_comm]
        have h1 := (hC x.1).dist_fixedPoint_le y₀
        have hx : dist y₀ (T x.1 y₀) < (1 - (K : ℝ)) * r := x.2
        have h3 : dist y₀ (T x.1 y₀) / (1 - K) < r := by
          rw [div_lt_iff₀ hK1]
          linarith
        linarith
      constructor
      · rintro ⟨-, hy⟩
        exact (hC x.1).fixedPoint_unique hy
      · rintro rfl
        exact ⟨hball, (hC x.1).fixedPoint_isFixedPt⟩
