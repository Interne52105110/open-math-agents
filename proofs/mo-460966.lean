import OMAStatements.S_mo_460966
import Mathlib

/-!
Surjectivity lets us test both properties on images of group elements.
-/

theorem OMA.solution : type_of% @OMA.S_mo_460966.main := by
  intro k G H V W _ _ _ _ _ _ _ q hq ρV ρW
  constructor
  · intro f
    constructor
    · intro h y
      obtain ⟨x, rfl⟩ := hq y
      exact h x
    · exact fun h x => h (q x)
  · intro S
    constructor
    · intro h y
      obtain ⟨x, rfl⟩ := hq y
      exact h x
    · exact fun h x => h (q x)
