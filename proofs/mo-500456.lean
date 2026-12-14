import OMAStatements.S_mo_500456
import Mathlib

/-!
Descend composition in each variable modulo every ideal power. The maps
commute with reduction by checking representatives. Compose compatible
families levelwise and check the category laws on representatives again.
-/

open OMA.S_mo_500456 in
theorem OMA.solution : type_of% @OMA.S_mo_500456.main := by
  intro R _ I C
  let S (M : Type) [AddCommGroup M] [Module R M] (n : ℕ) :=
    I ^ n • (⊤ : Submodule R M)
  let q {X Y Z : C.Obj} (n : ℕ) :
      AdicQuot R I (C.Hom Y Z) n →ₗ[R] AdicQuot R I (C.Hom X Y) n →ₗ[R]
        AdicQuot R I (C.Hom X Z) n := by
    let F : C.Hom Y Z →ₗ[R] AdicQuot R I (C.Hom X Y) n →ₗ[R]
        AdicQuot R I (C.Hom X Z) n := {
      toFun := fun g => (S (C.Hom X Y) n).mapQ (S (C.Hom X Z) n) (C.comp g)
        (Submodule.smul_top_le_comap_smul_top (I ^ n) _)
      map_add' := by
        intro g h
        apply LinearMap.ext
        rintro ⟨f⟩
        change Submodule.Quotient.mk (C.comp (g + h) f) =
          Submodule.Quotient.mk (C.comp g f + C.comp h f)
        rw [map_add, LinearMap.add_apply]
      map_smul' := by
        intro r g
        apply LinearMap.ext
        rintro ⟨f⟩
        change Submodule.Quotient.mk (C.comp (r • g) f) =
          Submodule.Quotient.mk (r • C.comp g f)
        rw [map_smul, LinearMap.smul_apply]
    }
    refine (S (C.Hom Y Z) n).liftQ F ?_
    intro g hg
    apply LinearMap.ext
    rintro ⟨f⟩
    change Submodule.Quotient.mk (C.comp g f) = 0
    exact Submodule.Quotient.mk_eq_zero _ |>.mpr
      (Submodule.smul_top_le_comap_smul_top (I ^ n)
        ((@C.comp X Y Z).flip f) hg)
  let P {X Y Z : C.Obj} :
      AdicCompletion R I (C.Hom Y Z) →ₗ[R] AdicCompletion R I (C.Hom X Y) →ₗ[R]
        AdicCompletion R I (C.Hom X Z) := {
    toFun := fun g => {
      toFun := fun f => ⟨fun n => q n (g.val n) (f.val n), by
        intro n
        change adicTransition I n (q (n+1) (g.val (n+1)) (f.val (n+1))) =
          q n (g.val n) (f.val n)
        rw [← g.property n, ← f.property n]
        generalize g.val (n+1) = a
        generalize f.val (n+1) = b
        obtain ⟨u⟩ := a
        obtain ⟨v⟩ := b
        rfl⟩
      map_add' := by
        intro a b
        exact Subtype.ext (funext fun n => map_add (q n (g.val n)) (a.val n) (b.val n))
      map_smul' := by
        intro r a
        exact Subtype.ext (funext fun n => map_smul (q n (g.val n)) r (a.val n))
    }
    map_add' := by
      intro a b
      exact LinearMap.ext fun f => Subtype.ext (funext fun n =>
        DFunLike.congr_fun (map_add (q n) (a.val n) (b.val n)) (f.val n))
    map_smul' := by
      intro r a
      exact LinearMap.ext fun f => Subtype.ext (funext fun n =>
        DFunLike.congr_fun (map_smul (q n) r (a.val n)) (f.val n))
  }
  refine ⟨fun X => toAdicCompletion I (C.id X), @P, ?_, ?_, ?_,
    fun _ => rfl, fun _ _ => rfl⟩
  · intro X Y f
    apply Subtype.ext
    funext n
    change q n (f.val n) (Submodule.Quotient.mk (C.id X)) = f.val n
    generalize f.val n = a
    obtain ⟨g⟩ := a
    exact congrArg Submodule.Quotient.mk (C.comp_id g)
  · intro X Y f
    apply Subtype.ext
    funext n
    change q n (Submodule.Quotient.mk (C.id Y)) (f.val n) = f.val n
    generalize f.val n = a
    obtain ⟨g⟩ := a
    exact congrArg Submodule.Quotient.mk (C.id_comp g)
  · intro W X Y Z h g f
    apply Subtype.ext
    funext n
    change q n (q n (h.val n) (g.val n)) (f.val n) =
      q n (h.val n) (q n (g.val n) (f.val n))
    generalize h.val n = a
    generalize g.val n = b
    generalize f.val n = c
    obtain ⟨u⟩ := a
    obtain ⟨v⟩ := b
    obtain ⟨w⟩ := c
    exact congrArg Submodule.Quotient.mk (C.comp_assoc u v w)
