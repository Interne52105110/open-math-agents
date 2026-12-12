import OMAStatements.S_mo_189113
import Mathlib

/-!
The statement is false. Take `Ω` the open unit ball and `u` the indicator of its complement.
Then `u = 1` on the frontier, `u = 0` on `Ω`, and since `Ω` is open `u` vanishes near each line
segment through a point of `Ω`, so all the iterated derivatives vanish there. At `x = 0`,
`dist(0, ∂Ω) = dist(0, sphere) > 0`, so `0 < F 1 d ≤ u 0 = 0`, a contradiction.
-/

open Filter Topology in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_189113.main) := by
  rintro ⟨F, hFpos, hF⟩
  have hΩ : IsOpen (Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) 1) := Metric.isOpen_ball
  have hfront : ∀ x ∈ frontier (Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) 1),
      Set.indicator (Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) 1)ᶜ (fun _ => (1 : ℝ)) x = 1 := by
    intro x hx
    rw [hΩ.frontier_eq] at hx
    exact Set.indicator_of_mem hx.2 _
  have hbd : ∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) 1,
      0 ≤ Set.indicator (Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) 1)ᶜ (fun _ => (1 : ℝ)) x ∧
      Set.indicator (Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) 1)ᶜ (fun _ => (1 : ℝ)) x ≤ 1 := by
    intro x hx
    rw [Set.indicator_of_notMem (Set.notMem_compl_iff.2 hx)]
    exact ⟨le_rfl, zero_le_one⟩
  have hharm : ∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) 1,
      ∑ i : Fin 3, deriv (fun s => deriv (fun r =>
        Set.indicator (Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) 1)ᶜ (fun _ => (1 : ℝ))
          (WithLp.toLp 2 (Function.update x.ofLp i r))) s) (x.ofLp i) = 0 := by
    intro x hx
    apply Finset.sum_eq_zero
    intro i _
    have hφ : Continuous (fun r : ℝ => WithLp.toLp 2 (Function.update x.ofLp i r)) :=
      (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).comp (continuous_const.update i continuous_id)
    have hW := hΩ.preimage hφ
    have hxi : x.ofLp i ∈
        (fun r : ℝ => WithLp.toLp 2 (Function.update x.ofLp i r)) ⁻¹'
          Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) 1 := by
      rw [Set.mem_preimage, Function.update_eq_self, WithLp.toLp_ofLp]
      exact hx
    have hg0 : ∀ s ∈ (fun r : ℝ => WithLp.toLp 2 (Function.update x.ofLp i r)) ⁻¹'
        Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) 1,
        (fun r => Set.indicator (Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) 1)ᶜ
          (fun _ => (1 : ℝ)) (WithLp.toLp 2 (Function.update x.ofLp i r))) =ᶠ[𝓝 s]
          (fun _ => (0 : ℝ)) :=
      fun s hs => Filter.eventually_of_mem (hW.mem_nhds hs)
        (fun r hr => Set.indicator_of_notMem (Set.notMem_compl_iff.2
          (show WithLp.toLp 2 (Function.update x.ofLp i r) ∈
            Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) 1 from hr)) (fun _ => (1 : ℝ)))
    have hd : deriv (fun r => Set.indicator (Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) 1)ᶜ
        (fun _ => (1 : ℝ)) (WithLp.toLp 2 (Function.update x.ofLp i r))) =ᶠ[𝓝 (x.ofLp i)]
        (fun _ => (0 : ℝ)) :=
      Filter.eventually_of_mem (hW.mem_nhds hxi)
        (fun s hs => (hg0 s hs).deriv_eq.trans (deriv_const s 0))
    exact hd.deriv_eq.trans (deriv_const _ 0)
  have hd0 : 0 < Metric.infDist (0 : EuclideanSpace ℝ (Fin 3))
      (frontier (Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) 1)) := by
    rw [frontier_ball 0 one_ne_zero,
      ← Metric.infDist_pos_iff_notMem_closure (NormedSpace.sphere_nonempty.2 zero_le_one),
      Metric.isClosed_sphere.closure_eq]
    simp
  have h1 := hF _ _ hΩ hfront hbd hharm 1 one_pos 0 (Metric.mem_ball_self one_pos)
  have h2 := hFpos 1 _ one_pos hd0
  rw [Set.indicator_of_notMem (Set.notMem_compl_iff.2 (Metric.mem_ball_self one_pos))] at h1
  linarith
