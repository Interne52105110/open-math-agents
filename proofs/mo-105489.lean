import OMAStatements.S_mo_105489
import Mathlib

/-!
Since w.symm ∘ w is the identity near any point z of the source, the chain rule gives
deriv w.symm (w z) * deriv w z = 1, so deriv w.symm (w z) = (deriv w z)⁻¹, and its h-th power is
(deriv w z) ^ (-h) because the argument of deriv w z is not π. The two laws then correspond
under the bijection z ↦ w z between the source and the target.
-/

theorem OMA.solution : type_of% @OMA.S_mo_105489.main := by
  intro w h f g hw hsy harg
  have conv : ∀ z ∈ w.source,
      deriv w.symm (w z) ^ (h : ℂ) = deriv w z ^ (-(h : ℂ)) := by
    intro z hz
    have hc : HasDerivAt (w.symm ∘ w) (deriv w.symm (w z) * deriv w z) z :=
      (hsy (w z) (w.map_source hz)).hasDerivAt.comp z (hw z hz).hasDerivAt
    have hev : (w.symm ∘ w) =ᶠ[nhds z] id := w.eventually_left_inverse hz
    have hid : HasDerivAt (w.symm ∘ w) 1 z := (hasDerivAt_id z).congr_of_eventuallyEq hev
    have hkey : deriv w.symm (w z) * deriv w z = 1 := hc.unique hid
    rw [eq_inv_of_mul_eq_one_left hkey, Complex.inv_cpow _ _ (harg z hz), Complex.cpow_neg]
  constructor
  · intro H u hu
    have hz := w.map_target hu
    have e1 := H _ hz
    have c := conv _ hz
    rw [w.right_inv hu] at e1 c
    rw [c]
    exact e1
  · intro H z hz
    have e1 := H _ (w.map_source hz)
    rw [w.left_inv hz, conv z hz] at e1
    exact e1
