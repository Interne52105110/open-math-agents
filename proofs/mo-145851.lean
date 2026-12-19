import OMAStatements.S_mo_145851
import Mathlib

/-!
Solve the triangular changes of basis using the inverse of t.
The gluing identity uses zw equal to one, and the supports meet only at zero.
-/

open OMA.S_mo_145851 in
theorem OMA.solution : type_of% @OMA.S_mo_145851.main := by
  intro K _
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro t z w h p
    simp only [M, infinityFrame, scale, finiteFrame, Prod.mk.injEq]
    grind
  · intro t ht z w
    refine ⟨fun p => (t⁻¹*p.1, p.2-z*(t⁻¹*p.1)),
      fun p => (p.2+w*(t⁻¹*p.1), -(t⁻¹*p.1)), ?_⟩
    rintro ⟨a,b⟩
    simp only [finiteFrame, infinityFrame, Prod.mk.injEq]
    grind
  · intro u v r
    simp [segre]
  · intro z p
    show p.1 + 0 * z * p.2 = p.1
    grind
  · intro a b ha hb he i hi
    grind
