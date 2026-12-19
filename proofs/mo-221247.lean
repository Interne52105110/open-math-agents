import OMAStatements.S_mo_221247
import Mathlib

/-!
For each p the Abel arc t ↦ ∫₀ᵗ W p has derivative W p 0 at 0 and stays in D, so F vanishes along it.
The chain rule gives L (W p 0) = 0. Writing L z = ∑ z i * L (e i), the independence hypothesis
forces every L (e i) to vanish, hence L = 0.
-/

open Filter in
open scoped Topology in
theorem OMA.solution : type_of% @OMA.S_mo_221247.main := by
  intro g _ P W D hW hind hD F L hF hFD
  have key : ∀ p, L (W p 0) = 0 := by
    intro p
    have harc : HasDerivAt (OMA.S_mo_221247.arc W p) (W p 0) 0 :=
      ((hW p).integral_hasStrictDerivAt 0 0).hasDerivAt
    have h0 : OMA.S_mo_221247.arc W p 0 = 0 := intervalIntegral.integral_same
    have hcomp : HasDerivAt (F ∘ OMA.S_mo_221247.arc W p) ((L.restrictScalars ℝ) (W p 0)) 0 :=
      HasFDerivAt.comp_hasDerivAt (l := F) (l' := L.restrictScalars ℝ) (0 : ℝ)
        (by rw [h0]; exact hF.restrictScalars ℝ) harc
    have ht : Tendsto (OMA.S_mo_221247.arc W p) (𝓝 0) (𝓝 0) := by
      have h := harc.continuousAt.tendsto
      rwa [h0] at h
    have hev : (F ∘ OMA.S_mo_221247.arc W p) =ᶠ[𝓝 0] fun _ => 0 := by
      filter_upwards [hD p, ht.eventually hFD] with t h1 h2 using h2 h1
    exact (hcomp.congr_of_eventuallyEq hev.symm).unique (hasDerivAt_const (0 : ℝ) (0 : ℂ))
  let c : Fin g → ℂ := fun i => L (fun j => if i = j then 1 else 0)
  have hsum (x : Fin g → ℂ) : L x = ∑ i, x i * c i :=
    L.toLinearMap.pi_apply_eq_sum_univ x
  have hc : c = 0 := hind c (fun p => (hsum _).symm.trans (key p))
  refine ContinuousLinearMap.ext fun z => ?_
  rw [hsum, hc]
  simp
