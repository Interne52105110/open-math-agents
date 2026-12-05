import OMAStatements.S_mo_245392
import Mathlib

/-!
Take X = Y = Unit. The type of functions G Unit → Unit has a single element, while
Unit → Bool × Unit has two distinct elements, so no equivalence can exist.
-/

theorem OMA.solution : type_of% @OMA.S_mo_245392.main := by
  rintro ⟨G, hG⟩
  obtain ⟨e⟩ := hG Unit Unit
  have h1 : e.symm (fun _ => (true, ())) = e.symm (fun _ => (false, ())) :=
    funext fun _ => rfl
  have h2 := congrFun (e.symm.injective h1) ()
  simp at h2
