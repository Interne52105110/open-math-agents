import OMAStatements.S_mo_317248
import Mathlib

/-!
Lift both coordinates uniquely and use injectivity on their common base.
The last equivariant map is forced to be the identity.
-/

open OMA.S_mo_317248 in
theorem OMA.solution : type_of% @OMA.S_mo_317248.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro A B C L M N u v s t a b c hu hv ha hb hc z
    obtain ⟨x,hx,ux⟩ := ha z.val.1
    obtain ⟨y,hy,uy⟩ := hb z.val.2
    have eq : u x = v y := hc _ _ (by rw [← hu, ← hv, hx, hy]; exact z.property)
    refine ⟨⟨(x,y),eq⟩, Subtype.ext (Prod.ext hx hy), ?_⟩
    intro w hw
    exact Subtype.ext (Prod.ext (ux _ (congrArg (fun p => p.val.1) hw))
      (uy _ (congrArg (fun p => p.val.2) hw)))
  · intro A B C u v
    constructor
    · intro h x
      obtain ⟨y,hy,uy⟩ := h (u x)
      exact ⟨⟨(x,y),hy.symm⟩,rfl,fun w hw =>
        Subtype.ext (Prod.ext hw (uy _ (w.property.symm.trans (congrArg u hw))))⟩
    · intro h y
      obtain ⟨x,hx,ux⟩ := h (v y)
      exact ⟨⟨(x,y),hx⟩,rfl,fun w hw =>
        Subtype.ext (Prod.ext (ux _ (w.property.trans (congrArg v hw))) hw)⟩
  · intro G I m e hr hl a b
    constructor
    · rintro ⟨f,he,h,k⟩
      have fix (x) : f x = x := by
        have eq := h e x
        rwa [hl, he, hl] at eq
      funext i
      have eq := k i e
      rwa [hr, fix, he, hr] at eq
    · rintro rfl
      exact ⟨id,rfl,fun _ _ => rfl,fun _ _ => rfl⟩
