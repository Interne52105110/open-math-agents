import OMAStatements.S_mo_385059
import Mathlib

/-!
A functor preserves a left inverse. Evaluation at the fixed point
is an equivariant left inverse to the constant function map.
-/

open CategoryTheory OMA.S_mo_385059 in
theorem OMA.solution : type_of% @OMA.S_mo_385059.main := by
  have split (k G : Type) [CommRing k] [Group G] (A B : Rep k G)
      (i : A ⟶ B) (r : B ⟶ A) (h : i ≫ r = 𝟙 A) (n : ℕ) :
      Function.Injective ((groupCohomology.functor k G n).map i).hom := by
    let F := groupCohomology.functor k G n
    have e : F.map i ≫ F.map r = 𝟙 (F.obj A) := by rw [← F.map_comp, h, F.map_id]
    have l : Function.LeftInverse (F.map r).hom (F.map i).hom := by
      intro x
      exact congrArg (fun f : F.obj A ⟶ F.obj A => f.hom x) e
    exact l.injective
  refine ⟨split, ?_⟩
  intro k G C _ _ _ A x hx
  let r : funRep (C := C) A ⟶ A := Rep.ofHom
    ({ toFun := fun (f : C → A.V) => f x
       map_add' := fun _ _ => rfl
       map_smul' := fun _ _ => rfl
       isIntertwining' := fun g => by
         ext f
         change A.ρ g (f (g⁻¹ • x)) = A.ρ g (f x)
         rw [hx] } : Representation.IntertwiningMap (funRep (C := C) A).ρ A.ρ)
  exact split k G A _ (constHom (C := C) A) r rfl
