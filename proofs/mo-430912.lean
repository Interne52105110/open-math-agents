import OMAStatements.S_mo_430912
import Mathlib

/-!
Take the function that is constantly zero; it is monotone. In any structure of the required kind
the level `V 0` has no elements, so `V 0` itself is an element of `V 1`, and then of `V ω`. So the
set of elements of `V ω` is not empty and its cardinal is not zero.
-/

theorem OMA.solution : type_of% @OMA.S_mo_430912.main := by
  refine ⟨fun _ => 0, fun _ _ _ => le_rfl, ?_⟩
  rintro ⟨D, E, V, h0, -, hsucc, hlim, hcard⟩
  have h1 := (hsucc 0 (V 0)).mpr (fun y hy => absurd hy (h0 y))
  have h2 := hlim (0 + 1) (V 0) h1
  have h3 := hcard Ordinal.omega0 le_rfl
  exact (Cardinal.mk_eq_zero_iff.mp h3).false ⟨V 0, h2⟩
