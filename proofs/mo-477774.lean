import OMAStatements.S_mo_477774
import Mathlib

/-!
Compare relations pointwise. Injectivity makes each domain projection a partial identity.
-/

open OMA.S_mo_477774 in
theorem OMA.solution : type_of% @OMA.S_mo_477774.main := by
  have extR {X Y : Type} {R S : ParBij X Y}
      (h : ∀ x y, R.rel x y ↔ S.rel x y) : R = S := by
    have e : R.rel = S.rel := funext fun x => funext fun y => propext (h x y)
    cases R
    cases S
    dsimp at e
    cases e
    rfl
  refine ⟨?_, ?_, ?_, fun _ _ _ => rfl, ?_, ?_, ?_, ?_⟩
  · intro X Y R
    apply extR
    simp [pbComp, pbId]
  · intro X Y R
    apply extR
    simp [pbComp, pbId]
  · intro W X Y Z R S T
    apply extR
    intro w z
    constructor
    · rintro ⟨y, ⟨x, h, g⟩, t⟩
      exact ⟨x, h, y, g, t⟩
    · rintro ⟨x, h, y, g, t⟩
      exact ⟨y, ⟨x, h, g⟩, t⟩
  · intro X
    exact extR fun _ _ => eq_comm
  · intro X Y Z R S
    apply extR
    simp [pbComp, pbDagger, and_comm]
  · intro X Y R
    apply extR
    intro x y
    constructor
    · rintro ⟨z, ⟨w, h, g⟩, t⟩
      exact (R.injective x z w h g).symm ▸ t
    · exact fun h => ⟨x, ⟨y, h, h⟩, h⟩
  · intro X Y Z R S
    apply extR
    intro x y
    constructor
    · rintro ⟨z, ⟨u, h, g⟩, v, t, s⟩
      obtain rfl := R.injective x z u h g
      obtain rfl := S.injective x y v t s
      exact ⟨x, ⟨v, t, t⟩, u, h, h⟩
    · rintro ⟨z, ⟨v, t, s⟩, u, h, g⟩
      obtain rfl := S.injective x z v t s
      obtain rfl := R.injective x y u h g
      exact ⟨x, ⟨u, h, h⟩, v, t, t⟩
