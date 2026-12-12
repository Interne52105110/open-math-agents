import OMAStatements.S_mo_465941
import Mathlib

/-!
Product rule for the bilinear map: the derivative of `b (u s) (u s)` is
`b u' (u t) + b (u t) u'`, which equals `2 * b u' (u t)` by symmetry.
-/

theorem OMA.solution : type_of% @OMA.S_mo_465941.main := by
  intro E _ _ b u u' t hsym hu
  have hc : HasDerivAt (fun s => b (u s)) (b u') t := b.hasFDerivAt.comp_hasDerivAt t hu
  have h1 : HasDerivAt (fun s => b (u s) (u s)) (b u' (u t) + b (u t) u') t :=
    hc.clm_apply hu
  have h2 : HasDerivAt (fun s => b (u s) (u s)) (2 * b u' (u t)) t := by
    refine h1.congr_deriv ?_
    rw [hsym (u t) u']
    ring
  refine ⟨h2, ?_⟩
  rw [h2.deriv]
  ring
