import OMAStatements.S_mo_368793
import Mathlib

/-!
The first four conjuncts are direct computations. For the last one: the crossing contains the origin,
so it is not eventually avoided; and a function vanishing on both axes near the origin has zero
derivative along both axis directions (chain rule along the curves z ↦ z • w), so its derivative is 0.
-/

open Filter Topology in
theorem OMA.solution : type_of% @OMA.S_mo_368793.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro p u v _
    show u.1 / p.1 * (v.2 / p.2) - u.2 / p.2 * (v.1 / p.1) = _
    rw [div_mul_div_comm, div_mul_div_comm, mul_comm p.2 p.1, ← sub_div]
  · intro u v
    show AnalyticAt ℂ (fun _ => u.1 * v.2 - u.2 * v.1) 0
    exact analyticAt_const
  · intro p u
    show u.1 * u.2 - u.2 * u.1 = 0
    ring
  · intro p u h
    have h1 : u.1 * 1 - u.2 * 0 = 0 := h (0, 1)
    have h2 : u.1 * 0 - u.2 * 1 = 0 := h (1, 0)
    refine Prod.ext ?_ ?_
    · show u.1 = 0
      linear_combination h1
    · show u.2 = 0
      linear_combination -h2
  · rintro (h | ⟨f, L, -, hL, hL0, hev⟩)
    · exact h.self_of_nhds (by show (0 : OMA.S_mo_368793.P).1 * (0 : OMA.S_mo_368793.P).2 = 0; simp)
    · have key : ∀ w : OMA.S_mo_368793.P,
          (∀ z : ℂ, OMA.S_mo_368793.crossing (z • w)) → L w = 0 := by
        intro w hw
        have hc := (hasDerivAt_id' (x := (0 : ℂ))).smul_const w
        rw [one_smul] at hc
        have hL' : HasFDerivAt f L ((fun z : ℂ => z • w) 0) := by
          show HasFDerivAt f L ((0 : ℂ) • w)
          rw [zero_smul]
          exact hL
        have hcomp := HasFDerivAt.comp_hasDerivAt (l := f) (f := fun z : ℂ => z • w) (x := (0 : ℂ))
          hL' hc
        have ht : Tendsto (fun z : ℂ => z • w) (𝓝 0) (𝓝 0) := by
          have hcont : Continuous fun z : ℂ => z • w := by fun_prop
          exact hcont.tendsto' 0 0 (zero_smul ℂ w)
        have hev' : ∀ᶠ z in 𝓝 (0 : ℂ), (f ∘ fun z : ℂ => z • w) z = 0 := by
          filter_upwards [ht.eventually hev] with z hz using hz.1 (hw z)
        have h2 : HasDerivAt (f ∘ fun z : ℂ => z • w) 0 0 :=
          (hasDerivAt_const (0 : ℂ) (0 : ℂ)).congr_of_eventuallyEq hev'
        exact hcomp.unique h2
      have e1 := key ((1 : ℂ), (0 : ℂ)) (fun z => by
        show (z • ((1 : ℂ), (0 : ℂ))).1 * (z • ((1 : ℂ), (0 : ℂ))).2 = 0
        simp)
      have e2 := key ((0 : ℂ), (1 : ℂ)) (fun z => by
        show (z • ((0 : ℂ), (1 : ℂ))).1 * (z • ((0 : ℂ), (1 : ℂ))).2 = 0
        simp)
      apply hL0
      refine ContinuousLinearMap.ext fun p => ?_
      have hp : p = p.1 • ((1 : ℂ), (0 : ℂ)) + p.2 • ((0 : ℂ), (1 : ℂ)) := by
        ext <;> simp
      rw [hp, map_add, map_smul, map_smul, e1, e2]
      simp
