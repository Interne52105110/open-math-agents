import OMAStatements.S_mo_378330
import Mathlib

/-!
If the integral equals `C`, take `z t = ∫ s in a..t, u s`: it vanishes at `a`, equals `C` at `b`, and
has derivative `u t` at every `t` by the fundamental theorem of calculus (`u` is continuous).
Conversely, if `z' = u` everywhere then `∫ t in a..b, u t = z b - z a = C`.
-/

theorem OMA.solution : type_of% @OMA.S_mo_378330.main := by
  intro a b C u hu
  constructor
  · intro h
    refine ⟨fun t => ∫ s in a..t, u s, intervalIntegral.integral_same, h, fun t => ?_⟩
    exact (hu.integral_hasStrictDerivAt a t).hasDerivAt
  · rintro ⟨z, hza, hzb, hz⟩
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hz t)
      (hu.intervalIntegrable a b), hza, hzb, sub_zero]
