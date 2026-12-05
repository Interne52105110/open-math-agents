import OMAStatements.S_mo_381130
import Mathlib

/-!
The quotient map by a continuous group action is an open quotient map. Hence the quotient is
connected (image of a connected space) and locally compact (open quotient image of a locally
compact space); it is Hausdorff because the action is proper.
-/

theorem OMA.solution : type_of% @OMA.S_mo_381130.main := by
  intro G M _ _ _ _ _ _ _ _ _ _
  have hq : IsOpenQuotientMap (Quotient.mk (MulAction.orbitRel G M)) :=
    MulAction.isOpenQuotientMap_quotientMk
  have h1 : ConnectedSpace (Quotient (MulAction.orbitRel G M)) := inferInstance
  have h2 : T2Space (Quotient (MulAction.orbitRel G M)) :=
    t2Space_quotient_mulAction_of_properSMul
  exact ⟨h1, hq.locallyCompactSpace, h2, hq⟩
