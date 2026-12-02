import OMAStatements.S_mo_372794
import Mathlib

/-!
A Borel subset of a Polish space is analytic, and continuous images of analytic sets are analytic.
-/

theorem OMA.solution : type_of% @OMA.S_mo_372794.main :=
  fun _ _ _ _ _ _ _ _ hs _ hf => hs.analyticSet.image_of_continuous hf
