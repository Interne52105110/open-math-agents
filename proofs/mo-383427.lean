import OMAStatements.S_mo_383427
import Mathlib

/-!
Product and chain rules give both partial derivatives explicitly; with E = exp(-t) and
w = (1+x)E - 1 they are -E f(w) - (1+x)E^2 f'(w) and E f(w) + (1+x)E^2 f'(w), which sum to 0.
-/

theorem OMA.solution : type_of% @OMA.S_mo_383427.main := by
  intro f f' hf t x u
  have hE : HasDerivAt (fun s => Real.exp (-s)) (Real.exp (-t) * -1) t := (hasDerivAt_neg t).exp
  have hin : HasDerivAt (fun s => (1+x)*Real.exp (-s) - 1) ((1+x)*(Real.exp (-t) * -1)) t :=
    (hE.const_mul (1+x)).sub_const 1
  have hfc := (hf ((1+x)*Real.exp (-t) - 1)).comp t hin
  have hy : HasDerivAt (fun y : ℝ => 1 + y) 1 x := (hasDerivAt_id' x).const_add 1
  have hin2 : HasDerivAt (fun y => (1+y)*Real.exp (-t) - 1) (1*Real.exp (-t)) x :=
    (hy.mul_const (Real.exp (-t))).sub_const 1
  have hfc2 := (hf ((1+x)*Real.exp (-t) - 1)).comp x hin2
  have hu2 := hfc2.const_mul (Real.exp (-t))
  refine ⟨_, _, hE.mul hfc, hy.mul hu2, ?_⟩
  ring
