import OMAStatements.S_mo_366789
import Mathlib

/-!
The variety `V(Δ)` does not see the differential consequence `u_tt = v_t` of the first equation
`u_t = v`. Take the jet at the origin with `u_tt = 1` and every other coordinate `0`: it lies in
`V(Δ)`. If it were the jet of a solution `(U, W)`, then `∂ₜU = W` near the origin, so the
derivatives of `∂ₜU` and `W` at the origin agree, which gives `1 = u_tt = v_t = 0`.
-/

theorem OMA.solution : type_of% @OMA.S_mo_366789.main := by
  intro h
  have key := Set.ext_iff.mp h
    (⟨(0, 0), ⟨0, 0, 0, 1, 0, 0⟩, ⟨0, 0, 0, 0, 0, 0⟩⟩ : OMA.S_mo_366789.Jet)
  obtain ⟨_, U, W, _, _, hev, hU, hW⟩ := key.mp ⟨rfl, rfl⟩
  have h1 : OMA.S_mo_366789.Dt U =ᶠ[nhds ((0 : ℝ), (0 : ℝ))] W := hev.mono fun p hp => hp.1
  have h2 : fderiv ℝ (OMA.S_mo_366789.Dt U) ((0 : ℝ), (0 : ℝ)) = fderiv ℝ W (0, 0) :=
    h1.fderiv_eq
  have h3 : fderiv ℝ (OMA.S_mo_366789.Dt U) ((0 : ℝ), (0 : ℝ)) (1, 0) = 1 :=
    congrArg OMA.S_mo_366789.Coords.tt hU
  have h4 : fderiv ℝ W ((0 : ℝ), (0 : ℝ)) (1, 0) = 0 :=
    congrArg OMA.S_mo_366789.Coords.t hW
  rw [h2, h4] at h3
  exact zero_ne_one h3
