import OMAStatements.S_mo_453835
import Mathlib

/-!
A presheaf `F` is small as soon as there are a small family of objects `gen j` and a natural,
pointwise surjective map `e` from the coproduct of the representables of the `gen j` to `F`:
take the kernel relation of `e`. This is applied to the terminal presheaf (one generator, the
terminal object), to binary products (generators `gen j × gen k`, using pairing) and to indexed
products (generators the products of the `gen (f i)` over choice functions `f`, using tupling
and choice). The distributivity map is injective by extensionality, and in Lean both its
surjectivity and the axiom of choice hold outright.
-/

open OMA.S_mo_453835 in
theorem OMA.solution : type_of% @OMA.S_mo_453835.main := by
  have KEY : ∀ (C : LocSmallCat) (F : Presheaf C) (Idx : Type) (gen : Idx → C.Obj)
      (e : ∀ X : C.Obj, (Σ j : Idx, C.Hom X (gen j)) → F.obj X),
      (∀ {X Y : C.Obj} (f : C.Hom X Y) (a : Σ j : Idx, C.Hom Y (gen j)),
        F.map f (e Y a) = e X ⟨a.1, C.comp f a.2⟩) →
      (∀ (X : C.Obj) (x : F.obj X), ∃ a, e X a = x) → IsSmallPresheaf F := by
    intro C F Idx gen e hn hs
    exact ⟨{ Idx := Idx
             gen := gen
             rel := fun {X} a b => e X a = e X b
             rel_nat := fun {_ _} f {a b} h =>
               (hn f a).symm.trans ((congrArg (F.map f) h).trans (hn f b))
             toObj := fun {X} => Quot.lift (e X) (fun _ _ h => h)
             invObj := fun {X} x => Quot.mk _ (Classical.choose (hs X x))
             left_inv := fun {X} q => Quot.inductionOn q
               (fun a => Quot.sound (Classical.choose_spec (hs X (e X a))))
             right_inv := fun {X} x => Classical.choose_spec (hs X x)
             toObj_nat := fun f a => hn f a }⟩
  refine ⟨fun C hC => ⟨?_, fun F G hF hG => ?_⟩,
    ⟨?_, ⟨fun _ I J h => ⟨fun i => Classical.choice (h i)⟩,
      fun _ I J A y => ⟨⟨fun i => (y i).1, fun i => (y i).2⟩, rfl⟩⟩⟩,
    fun C I hI F hF => ?_⟩
  · exact KEY C (termPsh C) Unit (fun _ => hC.one) (fun _ _ => PUnit.unit) (fun _ _ => rfl)
      (fun X _ => ⟨⟨(), hC.toOne X⟩, rfl⟩)
  · obtain ⟨P⟩ := hF
    obtain ⟨Q⟩ := hG
    refine KEY C (binProdPsh F G) (P.Idx × Q.Idx) (fun j => hC.prod (P.gen j.1) (Q.gen j.2))
      (fun X a =>
        (P.toObj (X := X) (Quot.mk _
            ⟨a.1.1, C.comp a.2 (hC.fst (P.gen a.1.1) (Q.gen a.1.2))⟩),
          Q.toObj (X := X) (Quot.mk _
            ⟨a.1.2, C.comp a.2 (hC.snd (P.gen a.1.1) (Q.gen a.1.2))⟩))) ?_ ?_
    · intro X Y f a
      refine Prod.ext ?_ ?_
      · show F.map f (P.toObj (Quot.mk _
            ⟨a.1.1, C.comp a.2 (hC.fst (P.gen a.1.1) (Q.gen a.1.2))⟩)) =
          P.toObj (Quot.mk _
            ⟨a.1.1, C.comp (C.comp f a.2) (hC.fst (P.gen a.1.1) (Q.gen a.1.2))⟩)
        rw [P.toObj_nat, C.assoc]
      · show G.map f (Q.toObj (Quot.mk _
            ⟨a.1.2, C.comp a.2 (hC.snd (P.gen a.1.1) (Q.gen a.1.2))⟩)) =
          Q.toObj (Quot.mk _
            ⟨a.1.2, C.comp (C.comp f a.2) (hC.snd (P.gen a.1.1) (Q.gen a.1.2))⟩)
        rw [Q.toObj_nat, C.assoc]
    · intro X (x : F.obj X × G.obj X)
      obtain ⟨⟨j, h⟩, hp⟩ := Quot.exists_rep (P.invObj x.1)
      obtain ⟨⟨k, g⟩, hq⟩ := Quot.exists_rep (Q.invObj x.2)
      refine ⟨⟨(j, k), hC.pair h g⟩, Prod.ext ?_ ?_⟩
      · show P.toObj (Quot.mk _
            ⟨j, C.comp (hC.pair h g) (hC.fst (P.gen j) (Q.gen k))⟩) = x.1
        rw [hC.pair_fst, hp, P.right_inv]
      · show Q.toObj (Quot.mk _
            ⟨k, C.comp (hC.pair h g) (hC.snd (P.gen j) (Q.gen k))⟩) = x.2
        rw [hC.pair_snd, hq, Q.right_inv]
  · intro I J A a b h
    obtain ⟨f, g⟩ := a
    obtain ⟨f', g'⟩ := b
    have hf : f = f' := funext fun i => congrArg Sigma.fst (congrFun h i)
    subst hf
    have hg : g = g' := funext fun i => sigma_mk_injective (congrFun h i)
    rw [hg]
  · have P : ∀ i, SmallPresentation (F i) := fun i => Classical.choice (hF i)
    refine KEY C (piPsh F) (∀ i, (P i).Idx) (fun j => hI.pi (fun i => (P i).gen (j i)))
      (fun X a i => (P i).toObj (X := X) (Quot.mk _
        ⟨a.1 i, C.comp a.2 (hI.proj (fun i => (P i).gen (a.1 i)) i)⟩)) ?_ ?_
    · intro X Y f a
      refine funext fun i => ?_
      show (F i).map f ((P i).toObj (Quot.mk _
          ⟨a.1 i, C.comp a.2 (hI.proj (fun i => (P i).gen (a.1 i)) i)⟩)) =
        (P i).toObj (Quot.mk _
          ⟨a.1 i, C.comp (C.comp f a.2) (hI.proj (fun i => (P i).gen (a.1 i)) i)⟩)
      rw [(P i).toObj_nat, C.assoc]
    · intro X (x : ∀ i, (F i).obj X)
      have h : ∀ i, ∃ r : Σ j : (P i).Idx, C.Hom X ((P i).gen j),
          Quot.mk _ r = (P i).invObj (x i) := fun i => Quot.exists_rep _
      choose r hr using h
      refine ⟨⟨fun i => (r i).1, hI.tuple (fun i => (r i).2)⟩, funext fun i => ?_⟩
      show (P i).toObj (Quot.mk _
          ⟨(r i).1, C.comp (hI.tuple (fun i => (r i).2))
            (hI.proj (fun i => (P i).gen (r i).1) i)⟩) = x i
      rw [hI.tuple_proj]
      exact (congrArg ((P i).toObj (X := X)) (hr i)).trans ((P i).right_inv (x i))
