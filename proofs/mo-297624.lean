import OMAStatements.S_mo_297624
import Mathlib

/-!
Maps out of the integers detect elements and bijections. A function on integer pairs that keeps the second coordinate only on the vertical axis respects integer scaling but is not additive.
-/

open CategoryTheory AddCommGrpCat OMA.S_mo_297624 in
theorem OMA.solution : type_of% @OMA.S_mo_297624.main := by
  classical
  constructor
  · intro C _ P
    constructor
    · rintro ⟨h, k⟩
      exact ⟨k, inferInstance⟩
    · exact fun h => h.1
  let Z := AddCommGrpCat.of ℤ
  let U : singletonInt.FullSubcategory := ⟨Z, rfl⟩
  let F := restrictedYoneda singletonInt
  have appEq {X Y : Type} {p q : X ⟶ Y} (h : p = q) (x : X) : p x = q x := by rw [h]
  have one {A : AddCommGrpCat.{0}} (a : A) : AddCommGrpCat.asHom a (1 : ℤ) = a := by simp
  constructor
  · constructor
    · constructor
      intro A B f g h
      apply AddCommGrpCat.hom_ext
      apply AddMonoidHom.ext
      intro a
      have e : AddCommGrpCat.asHom a ≫ f = AddCommGrpCat.asHom a ≫ g :=
        appEq (NatTrans.congr_app h (Opposite.op U)) (AddCommGrpCat.asHom a)
      have t := CategoryTheory.congr_fun e (1 : ℤ)
      change f (AddCommGrpCat.asHom a (1 : ℤ)) = g (AddCommGrpCat.asHom a (1 : ℤ)) at t
      rwa [one] at t
    · constructor
      intro A B f hf
      have bij : Function.Bijective (fun u : Z ⟶ A => u ≫ f) :=
        (CategoryTheory.isIso_iff_bijective ((F.map f).app (Opposite.op U))).mp (by infer_instance)
      apply (ConcreteCategory.isIso_iff_bijective f).mpr
      constructor
      · intro x y he
        apply asHom_injective
        apply bij.1
        apply int_hom_ext
        change f (AddCommGrpCat.asHom x (1 : ℤ)) = f (AddCommGrpCat.asHom y (1 : ℤ))
        rwa [one, one]
      · intro y
        obtain ⟨u, hu⟩ := bij.2 (AddCommGrpCat.asHom y)
        exact ⟨u (1 : ℤ), (CategoryTheory.congr_fun hu (1 : ℤ)).trans (one y)⟩
  · intro hd
    have full : F.Full := hd.1
    let B := AddCommGrpCat.of (ℤ × ℤ)
    let T (x : ℤ × ℤ) := if x.1 = 0 then x.2 else 0
    have scale (n : ℤ) (x : ℤ × ℤ) : T (n • x) = n • T x := by
      by_cases hn : n = 0
      · simp [hn, T]
      · simp [T, hn]
    have ex (A : AddCommGrpCat.{0}) (h : singletonInt A) (u : A ⟶ B) :
        ∃ v : A ⟶ Z, ∀ a : A, v a = T (u a) := by
      change A = AddCommGrpCat.of ℤ at h
      subst A
      refine ⟨AddCommGrpCat.asHom (G := Z) (T (u (1 : ℤ))), ?_⟩
      intro a
      change ℤ at a
      have e : u a = a • u (1 : ℤ) := by
        change u.hom a = a • u.hom (1 : ℤ)
        rw [← map_zsmul]
        simp
      rw [e, scale]
      rfl
    choose v hv using ex
    let t : F.obj B ⟶ F.obj Z :=
      { app := fun A => TypeCat.ofHom (v A.unop.obj A.unop.property)
        naturality := by
          intro A D f
          apply ConcreteCategory.hom_ext
          intro u
          apply AddCommGrpCat.hom_ext
          apply AddMonoidHom.ext
          intro x
          change v _ D.unop.property (f.unop.hom ≫ u) x =
            v _ A.unop.property u (f.unop.hom x)
          exact (hv _ D.unop.property (f.unop.hom ≫ u) x).trans
            (hv _ A.unop.property u (f.unop.hom x)).symm }
    obtain ⟨g, hg⟩ := F.map_surjective t
    have val (x : ℤ × ℤ) : g x = T x := by
      have e : AddCommGrpCat.asHom (G := B) x ≫ g = v Z U.property (AddCommGrpCat.asHom (G := B) x) :=
        appEq (NatTrans.congr_app hg (Opposite.op U)) (AddCommGrpCat.asHom (G := B) x)
      have q := CategoryTheory.congr_fun e (1 : ℤ)
      change g (AddCommGrpCat.asHom (G := B) x (1 : ℤ)) = v Z U.property _ (1 : ℤ) at q
      rw [hv, one] at q
      exact q
    have bad : g ((1,0) + (0,1) : ℤ × ℤ) = g (1,0) + g (0,1) := map_add g.hom _ _
    rw [val, val, val] at bad
    change (0 : ℤ) = 0 + 1 at bad
    omega