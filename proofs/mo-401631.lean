import OMAStatements.S_mo_401631
import Mathlib

/-!
sin is 1-Lipschitz and bounded by 1. v 0 = 1 since sin 0 = 0; on (0, π) sin is positive so v = 1/2 there,
giving the right limit 1/2. Continuity at 0 would force that limit to be v 0 = 1, a contradiction.
-/

open Filter Set Topology in
theorem OMA.solution : type_of% @OMA.S_mo_401631.main := by
  intro v
  have hv0 : v 0 = 1 := by
    show (1:ℝ)/(1 + if 0 < Real.sin 0 then 1 else 0) = 1
    simp
  have hlim : Tendsto v (𝓝[>] (0:ℝ)) (𝓝 (1/2:ℝ)) := by
    have hev : (fun _ : ℝ => (1/2:ℝ)) =ᶠ[𝓝[>] (0:ℝ)] v := by
      filter_upwards [Ioo_mem_nhdsGT Real.pi_pos] with x hx
      have hs : 0 < Real.sin x := Real.sin_pos_of_pos_of_lt_pi hx.1 hx.2
      show (1/2:ℝ) = 1/(1 + if 0 < Real.sin x then 1 else 0)
      rw [if_pos hs]
      norm_num
    exact tendsto_const_nhds.congr' hev
  refine ⟨Real.lipschitzWith_sin, fun x => Real.abs_sin_le_one x, hv0, hlim, ?_⟩
  intro hc
  have h1 := hc.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi (0:ℝ)))
  rw [hv0] at h1
  have h2 := tendsto_nhds_unique h1 hlim
  norm_num at h2
