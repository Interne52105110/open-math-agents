import OMAStatements.S_mo_207177
import Mathlib

/-!
Choose the positive part of the first deficit. Test degree two
at the two extreme shifts to recover the necessary bounds.
-/

open OMA.S_mo_207177 in
theorem OMA.solution : type_of% @OMA.S_mo_207177.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i a b x y
    unfold InMSCone InMSPolyhedron
    constructor
    · rintro ⟨u,v,h⟩
      omega
    · intro h
      exact ⟨(a-x).toNat, i-1-(a-x).toNat, by omega⟩
  · intro V a b c d ha hb h
    constructor
    · exact fun x y hxy => h.1 x y (by omega)
    · rintro i x y hi ⟨u,v,hu⟩
      exact h.2 i x y hi ⟨u,v,by omega⟩
  · intro V r a b h hr
    constructor
    · exact fun x y hxy => h 0 x y (by omega)
    · rintro i x y _ ⟨u,v,hu⟩
      exact h i x y (by omega)
  · intro a b m n
    constructor
    · intro h
      have h₁ := h.2 2 (m-1) (max n b) (by decide) ⟨1,0,by omega⟩
      have h₂ := h.2 2 (max m a) (n-1) (by decide) ⟨0,1,by omega⟩
      simp [p1p1ShiftVanishes] at h₁ h₂
      omega
    · intro h
      constructor
      · intros
        trivial
      · rintro i x y _ ⟨u,v,hu⟩
        unfold p1p1ShiftVanishes
        split
        · omega
        · split
          · omega
          · trivial
