import OMAStatements.S_mo_270904
import Mathlib

/-!
Take the one-object category of the free group on the type of all small types. Its only hom-set
is that group, which is not small: the generators embed the type of small types into it. It is a
groupoid, so every morphism is invertible and any functor to types, for instance a constant one,
reflects isomorphisms.
-/

open CategoryTheory in
theorem OMA.solution : type_of% @OMA.S_mo_270904.main := by
  refine ⟨SingleObj (FreeGroup (Type _)), SingleObj.category (FreeGroup (Type _)), ?_,
    (Functor.const _).obj PUnit, ⟨fun f _ => IsIso.of_groupoid f⟩⟩
  intro hls
  have h1 : Small (FreeGroup (Type _)) := hls.hom_small (SingleObj.star _) (SingleObj.star _)
  have h2 : Small (Type _) := @small_of_injective _ _ h1 _ FreeGroup.of_injective
  exact not_small_type h2
