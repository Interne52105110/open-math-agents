import OMAStatements.S_mo_464815
import Mathlib

/-!
Sheafification of the pushforward is isomorphic to that pushforward by
the counit. Restrict this isomorphism to the chart, then transport finite
local generators along it and along the induced kernel isomorphisms.
-/

open CategoryTheory AlgebraicGeometry CategoryTheory.Limits OMA.S_mo_464815 in
theorem OMA.solution : type_of% @OMA.S_mo_464815.main := by
  intro C D _ _ J K R S f _ _ φ V v F h
  have ft {M N : SheafOfModules V.ringCatSheaf} (e : M ≅ N) [M.IsFiniteType] :
      N.IsFiniteType := by
    obtain ⟨p, hp⟩ := SheafOfModules.IsFiniteType.exists_localGeneratorsData M
    let t (i : p.I) : M.over (p.X i) ≅ N.over (p.X i) :=
      (SheafOfModules.overFunctor _ (p.X i)).mapIso e
    have ep (i : p.I) : Epi (t i).hom := IsIso.epi_of_iso _
    let q : N.LocalGeneratorsData :=
      { I := p.I
        X := p.X
        coversTop := p.coversTop
        generators := fun i => (p.generators i).ofEpi
          (t i).hom }
    constructor
    use q
    constructor
    intro i
    have := hp.isFiniteType i
    exact inferInstanceAs ((p.generators i).ofEpi
      (t i).hom).IsFiniteType
  have ftU (U : V.Opens) {M N : SheafOfModules (V.ringCatSheaf.over U)}
      (e : M ≅ N) [M.IsFiniteType] : N.IsFiniteType := by
    obtain ⟨p, hp⟩ := SheafOfModules.IsFiniteType.exists_localGeneratorsData M
    let t (i : p.I) : M.over (p.X i) ≅ N.over (p.X i) :=
      (SheafOfModules.overFunctor _ (p.X i)).mapIso e
    have ep (i : p.I) : Epi (t i).hom := IsIso.epi_of_iso _
    let q : N.LocalGeneratorsData :=
      { I := p.I
        X := p.X
        coversTop := p.coversTop
        generators := fun i => (p.generators i).ofEpi
          (t i).hom }
    constructor
    use q
    constructor
    intro i
    have := hp.isFiniteType i
    exact inferInstanceAs ((p.generators i).ofEpi
      (t i).hom).IsFiniteType
  let A := (SheafOfModules.pushforward φ.hom).obj F
  let c : (pullback f φ).obj F ≅ A :=
    (asIso (PresheafOfModules.sheafificationAdjunction (𝟙 R.obj)).counit).app A
  let e : (restrict v).obj ((pullback f φ).obj F) ≅
      (restrict (compositeChart f v φ)).obj F := (restrict v).mapIso c
  obtain ⟨h₁, h₂⟩ := h
  refine ⟨⟨e⟩, ft e.symm, ?_⟩
  intro U n g
  let a := (SheafOfModules.overFunctor V.ringCatSheaf U).mapIso e
  have := h₂ U n (g ≫ a.hom)
  exact ftU U (kernelCompMono g a.hom)
