import OMAStatements.S_mo_511573
import Mathlib

/-!
For any regular cardinal, the free groups on its tails have zero inverse limit.
The sum of coordinates is nonzero on every tail. Thus the opposite of the
integers cannot be presentable at any regular cardinal.
-/

open CategoryTheory CategoryTheory.Limits Opposite OMA.S_mo_511573 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_511573.main) := by
  classical
  intro ha
  let X : FreeAb := ⟨AddCommGrpCat.of ℤ, inferInstanceAs (Module.Free ℤ ℤ)⟩
  have hp : IsPresentable.{0} (op X) := inferInstance
  obtain ⟨κ, hκ, hpres⟩ := hp.exists_cardinal
  have : IsCardinalPresentable (op X) κ := hpres
  let J := κ.ord.ToType
  have : NoMaxOrder J := Cardinal.noMaxOrder hκ.out.aleph0_le
  have : IsFiltered J := isFiltered_of_isCardinalFiltered J κ
  let T (i : J) := Finsupp.supported ℤ ℤ (Set.Ici i)
  let A (i : J) : FreeAb := ⟨AddCommGrpCat.of (T i), by
    change Module.Free ℤ (T i)
    exact Module.Free.of_equiv
      (Finsupp.supportedEquivFinsupp (M := ℤ) (R := ℤ) (Set.Ici i)).symm⟩
  let inc {i j : J} (h : i ≤ j) : A j ⟶ A i :=
    ObjectProperty.homMk (AddCommGrpCat.ofHom
      (Submodule.inclusion (show T j ≤ T i from
        Finsupp.supported_mono (Set.Ici_subset_Ici.mpr h))).toAddMonoidHom)
  let F : J ⥤ FreeAbᵒᵖ :=
    { obj := fun i => op (A i)
      map := fun f => (inc (leOfHom f)).op
      map_id := by intro i; rfl
      map_comp := by intro i j k f g; rfl }
  let Z : FreeAb := ⟨AddCommGrpCat.of PUnit.{1}, by
    change Module.Free ℤ PUnit.{1}
    infer_instance⟩
  let z (B C : FreeAb) : B ⟶ C :=
    ObjectProperty.homMk (AddCommGrpCat.ofHom (0 : B.obj →+ C.obj))
  have extop {B C : FreeAbᵒᵖ} (f g : B ⟶ C)
      (h : ∀ x : C.unop.obj, f.unop.hom.hom x = g.unop.hom.hom x) : f = g := by
    apply Quiver.Hom.unop_inj
    exact ObjectProperty.hom_ext _ (AddCommGrpCat.hom_ext (AddMonoidHom.ext h))
  have fromZ {B : FreeAbᵒᵖ} (f g : B ⟶ op Z) : f = g := by
    apply extop
    intro x
    rw [show x = 0 from Subsingleton.elim _ _, map_zero, map_zero]
  let c : Cocone F :=
    { pt := op Z
      ι := { app := fun i => (z Z (A i)).op
             naturality := fun _ _ _ => fromZ _ _ } }
  have hc : IsColimit c := by
    refine { desc := fun s => (z s.pt.unop Z).op
             fac := ?_
             uniq := ?_ }
    · intro s i
      apply extop
      intro x
      let v (j : J) : T j := (s.ι.app j).unop.hom.hom x
      change (0 : T i) = v i
      apply Subtype.ext
      apply Finsupp.ext
      intro a
      obtain ⟨j, hj⟩ := exists_gt (max i a)
      have u : i ⟶ j := homOfLE ((le_max_left i a).trans hj.le)
      have he := congrArg (fun f : F.obj i ⟶ s.pt => f.unop.hom.hom x) (s.w u)
      change (inc (leOfHom u)).hom.hom (v j) = v i at he
      rw [← he]
      change (0 : ℤ) = (v j).val a
      exact ((Finsupp.mem_supported' ℤ _).mp (v j).property a
        (not_le.mpr ((le_max_right i a).trans_lt hj))).symm
    · intro s m _
      apply extop
      intro x
      exact Subsingleton.elim _ _
  let i : J := Classical.choice IsFiltered.nonempty
  let S : (J →₀ ℤ) →+ ℤ := Finsupp.liftAddHom (fun _ => AddMonoidHom.id ℤ)
  let f : A i ⟶ X := ObjectProperty.homMk (AddCommGrpCat.ofHom
    (S.comp (T i).subtype.toAddMonoidHom))
  obtain ⟨j, u, hu⟩ := IsCardinalPresentable.exists_eq_of_isColimit' κ hc
    (i := i) f.op (z (A i) X).op (fromZ _ _)
  let e : T j := ⟨Finsupp.single j 1, Finsupp.single_mem_supported ℤ 1 (Set.mem_Ici.mpr (le_refl j))⟩
  have he := congrArg (fun g : op X ⟶ F.obj j => g.unop.hom.hom e) hu
  change S (Finsupp.single j 1) = 0 at he
  rw [show S (Finsupp.single j 1) = 1 from Finsupp.liftAddHom_apply_single
    (fun _ : J => AddMonoidHom.id ℤ) j 1] at he
  exact one_ne_zero he
