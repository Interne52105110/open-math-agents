import OMAStatements.S_mo_426532
import Mathlib

/-!
The adjunction gives `coyoneda (L X) ≅ R ⋙ coyoneda X`. Forward direction: compose the
preservation by `R` with the preservation by `coyoneda X`. Backward direction: the functors
`coyoneda (X i)` jointly reflect isomorphisms and preserve the colimit of `K ⋙ R`, so a cocone
`R.mapCocone c` is a colimit as soon as its images under all `coyoneda (X i)` are, which holds
because `R ⋙ coyoneda (X i) ≅ coyoneda (L (X i))` preserves colimits.
-/

open CategoryTheory Limits Opposite in
theorem OMA.solution : type_of% @OMA.S_mo_426532.main := by
  intro C _ D _ J _ _ L R a I X hX hP
  have e : ∀ i, coyoneda.obj (op (L.obj (X i))) ≅ R ⋙ coyoneda.obj (op (X i)) :=
    fun i => a.compCoyonedaIso.app (op (X i))
  constructor
  · intro hR i
    have := hP i
    exact preservesColimitsOfShape_of_natIso (e i).symm
  · intro hL
    have hRX : ∀ i, PreservesColimitsOfShape J (R ⋙ coyoneda.obj (op (X i))) := fun i => by
      have := hL i
      exact preservesColimitsOfShape_of_natIso (e i)
    constructor
    intro K
    constructor
    intro c hc
    exact ⟨hX.jointlyReflectsColimit
      (fun i => isColimitOfPreserves (R ⋙ coyoneda.obj (op (X i))) hc)⟩
