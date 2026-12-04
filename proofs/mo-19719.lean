import OMAStatements.S_mo_19719
import Mathlib

/-!
The co-Yoneda embedding is fully faithful, so its corestriction to its essential image is fully
faithful and essentially surjective, hence an equivalence of categories.
-/

open CategoryTheory in
theorem OMA.solution : type_of% @OMA.S_mo_19719.main := by
  intro C _ _ _
  have hE : (coyoneda (C := CommMon C)).toEssImage.IsEquivalence := {}
  exact ⟨(coyoneda (C := CommMon C)).toEssImage.asEquivalence⟩
