import OMAStatements.S_mo_196422
import Mathlib

/-!
P t g is the translate x ↦ g (x + t): the semigroup laws are associativity of addition,
continuity and decay at infinity follow since translation is a homeomorphism, and strong
continuity is uniform continuity of g. For the killed process, the tent function
max 0 (1 - |x|) gives value 0 at -1 but values close to 1 just left of -1.
-/

open Filter Topology in
theorem OMA.solution : type_of% @OMA.S_mo_196422.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro g
    funext x
    show g (x + 0) = g x
    rw [add_zero]
  · intro s t g
    funext x
    show g (x + s + t) = g (x + (s + t))
    rw [add_assoc]
  · intro t g
    refine ⟨?_, ?_⟩
    · show Continuous fun x => g (x + t)
      exact (map_continuous g).comp (continuous_add_const t)
    · show Tendsto (fun x => g (x + t)) (cocompact ℝ) (𝓝 0)
      exact (ZeroAtInftyContinuousMapClass.zero_at_infty g).comp
        (Homeomorph.addRight t).isClosedEmbedding.tendsto_cocompact
  · intro g ε hε
    obtain ⟨δ, hδ, h⟩ :=
      Metric.uniformContinuous_iff.mp (ZeroAtInftyContinuousMap.uniformContinuous g) ε hε
    refine ⟨δ, hδ, fun t ht x => ?_⟩
    show dist (g (x + t)) (g x) < ε
    apply h
    rw [Real.dist_eq, add_sub_cancel_left, abs_of_nonneg ht.1]
    exact ht.2
  · refine ⟨fun x => max 0 (1 - |x|), by fun_prop, ?_, ?_⟩
    · refine HasCompactSupport.intro (isCompact_Icc (a := (-1 : ℝ)) (b := 1)) fun x hx => ?_
      have hn : ¬ |x| ≤ 1 := fun h => hx (abs_le.mp h)
      apply max_eq_left
      linarith [not_le.mp hn]
    · intro hc
      have h0 : ∃ u ∈ Set.Icc (0 : ℝ) 1, OMA.S_mo_196422.X (-1) u = 0 :=
        ⟨1, ⟨zero_le_one, le_rfl⟩, by norm_num [OMA.S_mo_196422.X]⟩
      have hk0 : OMA.S_mo_196422.killed 1 (fun x => max 0 (1 - |x|)) (-1) = 0 := by
        unfold OMA.S_mo_196422.killed
        rw [if_pos h0]
      have hkx : ∀ x : ℝ, x < -1 → OMA.S_mo_196422.killed 1 (fun x => max 0 (1 - |x|)) x =
          OMA.S_mo_196422.P 1 (fun x => max 0 (1 - |x|)) x := by
        intro x hx
        have h : ¬ ∃ u ∈ Set.Icc (0 : ℝ) 1, OMA.S_mo_196422.X x u = 0 := by
          rintro ⟨u, hu, hxu⟩
          unfold OMA.S_mo_196422.X at hxu
          linarith [hu.2]
        unfold OMA.S_mo_196422.killed
        rw [if_neg h]
      obtain ⟨δ, hδ, hδc⟩ := Metric.continuous_iff.mp hc (-1) (1 / 2) (by norm_num)
      have hm1 : min (δ / 2) (1 / 2) ≤ δ / 2 := min_le_left _ _
      have hm2 : min (δ / 2) (1 / 2) ≤ 1 / 2 := min_le_right _ _
      have hm0 : 0 < min (δ / 2) (1 / 2) := lt_min (by linarith) (by norm_num)
      have key := hδc (-1 - min (δ / 2) (1 / 2)) (by
        rw [Real.dist_eq, show -1 - min (δ / 2) (1 / 2) - -1 = -min (δ / 2) (1 / 2) by ring,
          abs_neg, abs_of_pos hm0]
        linarith)
      have hv : OMA.S_mo_196422.P 1 (fun x => max 0 (1 - |x|)) (-1 - min (δ / 2) (1 / 2)) =
          1 - min (δ / 2) (1 / 2) := by
        show max 0 (1 - |-1 - min (δ / 2) (1 / 2) + 1|) = 1 - min (δ / 2) (1 / 2)
        rw [show -1 - min (δ / 2) (1 / 2) + 1 = -min (δ / 2) (1 / 2) by ring, abs_neg,
          abs_of_pos hm0]
        exact max_eq_right (by linarith)
      rw [hk0, hkx _ (by linarith), hv, Real.dist_eq, sub_zero, abs_of_pos (by linarith)] at key
      linarith
