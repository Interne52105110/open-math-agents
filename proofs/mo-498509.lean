import OMAStatements.S_mo_498509
import Mathlib

/-!
Everything is a diagram chase with the triangle identities and naturality.
The key tool is that a map `p : A → R B` is determined by its transpose `ε_B ∘ L p`
(`transInj`), and that the transpose of the Kashiwara-Schapira morphism is
`g⁻¹ ε ∘ γ` (`Hb`). Naturality, uniqueness, the comparison with the canonical mate,
the two-sided inverse built from the mate of `α⁻¹`, and vertical pasting (with the
composite adjunction) all reduce to equalities of transposes.
The Sierpinski example is computed explicitly: the morphism is the inclusion of
`ker(id) = 0` into `ℤ`, which has no section.
-/

open OMA.S_mo_498509 in
theorem OMA.solution : type_of% @OMA.S_mo_498509.main := by
  have recon : ∀ {C D : Cat} {L : Functor C D} {R : Functor D C} (a : Adjunction L R)
      {A : C.Obj} {B : D.Obj} (p : C.Hom A (R.obj B)),
      p = C.comp (R.map (D.comp (a.counit.app B) (L.map p))) (a.unit.app A) := by
    intro C D L R a A B p
    have hn : C.comp (R.map (L.map p)) (a.unit.app A) = C.comp (a.unit.app (R.obj B)) p :=
      a.unit.naturality p
    rewrite (config := { transparency := .default })
      [R.map_comp, C.comp_assoc, hn, ← C.comp_assoc, a.right_triangle, C.id_comp]
    rfl
  have transInj : ∀ {C D : Cat} {L : Functor C D} {R : Functor D C} (a : Adjunction L R)
      {A : C.Obj} {B : D.Obj} (p q : C.Hom A (R.obj B)),
      D.comp (a.counit.app B) (L.map p) = D.comp (a.counit.app B) (L.map q) → p = q := by
    intro C D L R a A B p q h
    rw [recon a p, recon a q, h]
  have counitR : ∀ {C D : Cat} {L : Functor C D} {R : Functor D C} (a : Adjunction L R)
      {B B' W : D.Obj} (k : D.Hom B' B) (r : D.Hom W (L.obj (R.obj B'))),
      D.comp (a.counit.app B) (D.comp (L.map (R.map k)) r) =
        D.comp k (D.comp (a.counit.app B') r) := by
    intro C D L R a B B' W k r
    have hn : D.comp k (a.counit.app B') = D.comp (a.counit.app B) (L.map (R.map k)) :=
      a.counit.naturality k
    rewrite (config := { transparency := .default }) [← D.comp_assoc, ← hn, D.comp_assoc]
    rfl
  have ltR : ∀ {C D : Cat} {L : Functor C D} {R : Functor D C} (a : Adjunction L R)
      (X : C.Obj) {W : D.Obj} (r : D.Hom W (L.obj X)),
      D.comp (a.counit.app (L.obj X)) (D.comp (L.map (a.unit.app X)) r) = r := by
    intro C D L R a X W r
    rewrite (config := { transparency := .default }) [← D.comp_assoc, a.left_triangle, D.id_comp]
    rfl
  have Hb : ∀ {CX CY CX' CY' : Cat} {f_shriek : Functor CY CX} {f_upper : Functor CX CY}
      (adj_f : Adjunction f_shriek f_upper) {f'_shriek : Functor CY' CX'}
      {f'_upper : Functor CX' CY'} (adj_f' : Adjunction f'_shriek f'_upper)
      {g_inv : Functor CX CX'} {g'_inv : Functor CY CY'}
      (γ : NatTrans (compFunctor f'_shriek g'_inv) (compFunctor g_inv f_shriek)) (X : CX.Obj),
      CX'.comp (adj_f'.counit.app (g_inv.obj X)) (f'_shriek.map (ksMorphismApp adj_f adj_f' γ X)) =
        CX'.comp (g_inv.map (adj_f.counit.app X)) (γ.app (f_upper.obj X)) := by
    intro CX CY CX' CY' f_shriek f_upper adj_f f'_shriek f'_upper adj_f' g_inv g'_inv γ X
    unfold ksMorphismApp
    rewrite (config := { transparency := .default })
      [f'_shriek.map_comp, f'_shriek.map_comp, counitR adj_f', counitR adj_f',
        adj_f'.left_triangle, CX'.comp_id]
    rfl
  have P1 : ∀ {CX CY CX' CY' : Cat}
      {f_shriek : Functor CY CX} {f_upper : Functor CX CY}
      (adj_f : Adjunction f_shriek f_upper)
      {f'_shriek : Functor CY' CX'} {f'_upper : Functor CX' CY'}
      (adj_f' : Adjunction f'_shriek f'_upper)
      {g_inv : Functor CX CX'} {g'_inv : Functor CY CY'}
      (γ : NatTrans (compFunctor f'_shriek g'_inv) (compFunctor g_inv f_shriek)),
      ∃ μ : NatTrans (compFunctor g'_inv f_upper) (compFunctor f'_upper g_inv),
        (∀ X, μ.app X = ksMorphismApp adj_f adj_f' γ X) ∧
        (∀ X, CX'.comp (adj_f'.counit.app (g_inv.obj X)) (f'_shriek.map (μ.app X)) =
          CX'.comp (g_inv.map (adj_f.counit.app X)) (γ.app (f_upper.obj X))) ∧
        (∀ (ν : NatTrans (compFunctor g'_inv f_upper) (compFunctor f'_upper g_inv)),
          (∀ X, CX'.comp (adj_f'.counit.app (g_inv.obj X)) (f'_shriek.map (ν.app X)) =
            CX'.comp (g_inv.map (adj_f.counit.app X)) (γ.app (f_upper.obj X))) →
          ∀ X, ν.app X = μ.app X) := by
    intro CX CY CX' CY' f_shriek f_upper adj_f f'_shriek f'_upper adj_f' g_inv g'_inv γ
    refine ⟨⟨fun X => ksMorphismApp adj_f adj_f' γ X, fun {X Y} k => ?_⟩, fun _ => rfl,
      fun X => Hb adj_f adj_f' γ X,
      fun ν hν X => transInj adj_f' _ _ ((hν X).trans (Hb adj_f adj_f' γ X).symm)⟩
    apply transInj adj_f'
    rewrite (config := { transparency := .default })
      [f'_shriek.map_comp ((compFunctor f'_upper g_inv).map k) (ksMorphismApp adj_f adj_f' γ X),
       f'_shriek.map_comp (ksMorphismApp adj_f adj_f' γ Y) ((compFunctor g'_inv f_upper).map k),
       counitR adj_f' (g_inv.map k) (f'_shriek.map (ksMorphismApp adj_f adj_f' γ X)),
       Hb adj_f adj_f' γ X,
       ← CX'.comp_assoc (adj_f'.counit.app (g_inv.obj Y))
         (f'_shriek.map (ksMorphismApp adj_f adj_f' γ Y)),
       Hb adj_f adj_f' γ Y,
       CX'.comp_assoc (g_inv.map (adj_f.counit.app Y)) (γ.app (f_upper.obj Y)),
       ← γ.naturality (f_upper.map k),
       ← CX'.comp_assoc (g_inv.map (adj_f.counit.app Y)),
       ← g_inv.map_comp (adj_f.counit.app Y),
       ← adj_f.counit.naturality k,
       g_inv.map_comp _ (adj_f.counit.app X),
       CX'.comp_assoc (g_inv.map _) (g_inv.map (adj_f.counit.app X))]
    rfl
  have P2 : ∃ (adj_i : Adjunction iShriek iUpper)
      (adj_id : Adjunction (idFunctor AbCat) (idFunctor AbCat))
      (β : NatIso (compFunctor iInv iShriek) (compFunctor (idFunctor AbCat) (idFunctor AbCat))),
      (∀ (F : SierpSheaf) (x : (kerAbGrp F.res).Carrier),
        (ksMorphismApp adj_i adj_id β.inv F).toFun x = x.1) ∧
      (¬ ∃ ψ : AbHom (iInv.obj constZSheaf) (iUpper.obj constZSheaf),
        AbCat.comp (ksMorphismApp adj_i adj_id β.inv constZSheaf) ψ =
          AbCat.id (iInv.obj constZSheaf)) := by
    have abext : ∀ {A B : AbGrp} (f g : AbHom A B), f.toFun = g.toFun → f = g := by
      intro A B f g h
      cases f
      cases g
      cases h
      rfl
    have sext : ∀ {F G : SierpSheaf} (φ ψ : SierpHom F G),
        φ.mapC = ψ.mapC → φ.mapO = ψ.mapO → φ = ψ := by
      intro F G φ ψ h1 h2
      cases φ
      cases ψ
      cases h1
      cases h2
      rfl
    refine ⟨{ unit := ⟨fun M => ⟨fun a => ⟨a, rfl⟩, fun _ _ => rfl, rfl⟩, fun _ => rfl⟩
              counit := ⟨fun F => ⟨⟨fun x => x.1, fun _ _ => rfl, rfl⟩,
                  ⟨fun _ => F.stalkO.zero, fun _ _ => (F.stalkO.zero_add _).symm, rfl⟩,
                  fun x => x.2⟩,
                fun {_ _} φ => sext _ _ rfl (abext _ _ (funext fun _ => φ.mapO.map_zero))⟩
              left_triangle := fun _ => rfl
              right_triangle := fun _ => rfl },
            { unit := ⟨fun M => AbCat.id M, fun _ => rfl⟩
              counit := ⟨fun M => AbCat.id M, fun _ => rfl⟩
              left_triangle := fun _ => rfl
              right_triangle := fun _ => rfl },
            { hom := ⟨fun M => AbCat.id M, fun _ => rfl⟩
              inv := ⟨fun M => AbCat.id M, fun _ => rfl⟩
              inv_hom := fun _ => rfl
              hom_inv := fun _ => rfl }, fun _ _ => rfl, ?_⟩
    rintro ⟨ψ, hψ⟩
    have h1 := congrArg (fun φ => AbHom.toFun φ (1 : ℤ)) hψ
    have h2 : @Eq ℤ (Subtype.val (ψ.toFun (1 : ℤ))) 0 := Subtype.property (ψ.toFun (1 : ℤ))
    have h3 : @Eq ℤ (Subtype.val (ψ.toFun (1 : ℤ))) 1 := h1
    omega
  have P3 : ∀ {CX CY CX' CY' : Cat}
      {f_shriek : Functor CY CX} {f_upper : Functor CX CY}
      (adj_f : Adjunction f_shriek f_upper)
      {f'_shriek : Functor CY' CX'} {f'_upper : Functor CX' CY'}
      (adj_f' : Adjunction f'_shriek f'_upper)
      {g_shriek : Functor CX' CX} {g_inv : Functor CX CX'}
      (adj_g : Adjunction g_shriek g_inv)
      {g'_shriek : Functor CY' CY} {g'_inv : Functor CY CY'}
      (adj_g' : Adjunction g'_shriek g'_inv)
      (α : NatIso (compFunctor g_shriek f'_shriek) (compFunctor f_shriek g'_shriek)),
      ∃ (γ : NatTrans (compFunctor f'_shriek g'_inv) (compFunctor g_inv f_shriek))
        (μIso : NatIso (compFunctor g'_inv f_upper) (compFunctor f'_upper g_inv)),
        (∀ Y, γ.app Y = bcBaseChangeApp adj_g adj_g' α.hom Y) ∧
        (∀ X, μIso.hom.app X = ksMorphismApp adj_f adj_f' γ X) ∧
        (∀ X, ksMorphismApp adj_f adj_f' γ X =
          canonicalRightMateApp adj_f adj_f' adj_g adj_g' α.hom X) := by
    intro CX CY CX' CY' f_shriek f_upper adj_f f'_shriek f'_upper adj_f' g_shriek g_inv adj_g
      g'_shriek g'_inv adj_g' α
    have Tbc : ∀ Y, CX.comp (adj_g.counit.app (f_shriek.obj Y))
        (g_shriek.map (bcBaseChangeApp adj_g adj_g' α.hom Y)) =
        CX.comp (f_shriek.map (adj_g'.counit.app Y)) (α.hom.app (g'_inv.obj Y)) := by
      intro Y
      unfold bcBaseChangeApp
      rewrite (config := { transparency := .default })
        [g_shriek.map_comp, g_shriek.map_comp, counitR adj_g, counitR adj_g,
          adj_g.left_triangle, CX.comp_id]
      rfl
    obtain ⟨γ, hγ⟩ : ∃ γ : NatTrans (compFunctor f'_shriek g'_inv) (compFunctor g_inv f_shriek),
        ∀ Y, γ.app Y = bcBaseChangeApp adj_g adj_g' α.hom Y := by
      refine ⟨⟨fun Y => bcBaseChangeApp adj_g adj_g' α.hom Y, fun {Y1 Y2} k => ?_⟩, fun _ => rfl⟩
      apply transInj adj_g
      rewrite (config := { transparency := .default })
        [g_shriek.map_comp ((compFunctor g_inv f_shriek).map k)
            (bcBaseChangeApp adj_g adj_g' α.hom Y1),
         counitR adj_g (f_shriek.map k), Tbc Y1,
         g_shriek.map_comp (bcBaseChangeApp adj_g adj_g' α.hom Y2),
         ← CX.comp_assoc (adj_g.counit.app (f_shriek.obj Y2))
            (g_shriek.map (bcBaseChangeApp adj_g adj_g' α.hom Y2)),
         Tbc Y2, CX.comp_assoc (f_shriek.map (adj_g'.counit.app Y2)),
         ← α.hom.naturality (g'_inv.map k),
         ← CX.comp_assoc (f_shriek.map (adj_g'.counit.app Y2)),
         ← f_shriek.map_comp (adj_g'.counit.app Y2),
         ← adj_g'.counit.naturality k,
         f_shriek.map_comp _ (adj_g'.counit.app Y1),
         CX.comp_assoc (f_shriek.map _) (f_shriek.map (adj_g'.counit.app Y1))]
      rfl
    have Tγ : ∀ Y, CX.comp (adj_g.counit.app (f_shriek.obj Y)) (g_shriek.map (γ.app Y)) =
        CX.comp (f_shriek.map (adj_g'.counit.app Y)) (α.hom.app (g'_inv.obj Y)) := by
      intro Y
      rw [hγ]
      exact Tbc Y
    obtain ⟨μ, hμ, hμT, -⟩ := P1 adj_f adj_f' γ
    obtain ⟨ν, hν⟩ : ∃ ν : ∀ X : CX.Obj,
        CY'.Hom (f'_upper.obj (g_inv.obj X)) (g'_inv.obj (f_upper.obj X)),
        ∀ X, ν X = CY'.comp (g'_inv.map (f_upper.map (CX.comp (adj_g.counit.app X)
            (g_shriek.map (adj_f'.counit.app (g_inv.obj X))))))
          (CY'.comp (g'_inv.map (f_upper.map (α.inv.app (f'_upper.obj (g_inv.obj X)))))
            (CY'.comp (g'_inv.map (adj_f.unit.app (g'_shriek.obj (f'_upper.obj (g_inv.obj X)))))
              (adj_g'.unit.app (f'_upper.obj (g_inv.obj X))))) := ⟨_, fun _ => rfl⟩
    have Tν : ∀ X, CY.comp (adj_g'.counit.app (f_upper.obj X)) (g'_shriek.map (ν X)) =
        CY.comp (f_upper.map (CX.comp (adj_g.counit.app X)
            (g_shriek.map (adj_f'.counit.app (g_inv.obj X)))))
          (CY.comp (f_upper.map (α.inv.app (f'_upper.obj (g_inv.obj X))))
            (adj_f.unit.app (g'_shriek.obj (f'_upper.obj (g_inv.obj X))))) := by
      intro X
      rw [hν]
      rewrite (config := { transparency := .default })
        [g'_shriek.map_comp, g'_shriek.map_comp, g'_shriek.map_comp, counitR adj_g',
          counitR adj_g', counitR adj_g', adj_g'.left_triangle, CY.comp_id]
      rfl
    have hI : ∀ X, CY'.comp (μ.app X) (ν X) = CY'.id (f'_upper.obj (g_inv.obj X)) := by
      intro X
      apply transInj adj_f'
      rewrite (config := { transparency := .default })
        [f'_shriek.map_comp (μ.app X) (ν X),
         ← CX'.comp_assoc (adj_f'.counit.app (g_inv.obj X)), hμT X, CX'.comp_assoc,
         f'_shriek.map_id, CX'.comp_id]
      apply transInj adj_g
      rewrite (config := { transparency := .default })
        [g_shriek.map_comp (g_inv.map (adj_f.counit.app X)),
         g_shriek.map_comp (γ.app (f_upper.obj X)),
         counitR adj_g (adj_f.counit.app X),
         ← CX.comp_assoc (adj_g.counit.app (f_shriek.obj (f_upper.obj X)))
           (g_shriek.map (γ.app (f_upper.obj X))),
         Tγ, CX.comp_assoc (f_shriek.map (adj_g'.counit.app (f_upper.obj X))),
         ← α.hom.naturality (ν X),
         ← CX.comp_assoc (f_shriek.map (adj_g'.counit.app (f_upper.obj X))),
         ← f_shriek.map_comp (adj_g'.counit.app (f_upper.obj X)), Tν,
         f_shriek.map_comp, f_shriek.map_comp, CX.comp_assoc, CX.comp_assoc,
         counitR adj_f, counitR adj_f, ltR adj_f, α.inv_hom, CX.comp_id]
      rfl
    have hII : ∀ X, CY'.comp (ν X) (μ.app X) = CY'.id (g'_inv.obj (f_upper.obj X)) := by
      intro X
      apply transInj adj_g'
      rewrite (config := { transparency := .default })
        [g'_shriek.map_comp (ν X) (μ.app X),
         ← CY.comp_assoc (adj_g'.counit.app (f_upper.obj X)), Tν, g'_shriek.map_id, CY.comp_id,
         CY.comp_assoc, CY.comp_assoc, ← adj_f.unit.naturality (g'_shriek.map (μ.app X))]
      apply transInj adj_f
      rewrite (config := { transparency := .default })
        [f_shriek.map_comp, f_shriek.map_comp, f_shriek.map_comp, counitR adj_f, counitR adj_f,
         counitR adj_f, adj_f.left_triangle, CX.comp_id, ← α.inv.naturality (μ.app X),
         CX.comp_assoc (adj_g.counit.app X),
         ← CX.comp_assoc (g_shriek.map (adj_f'.counit.app (g_inv.obj X))),
         ← g_shriek.map_comp (adj_f'.counit.app (g_inv.obj X)), hμT X, g_shriek.map_comp,
         CX.comp_assoc (g_shriek.map (g_inv.map (adj_f.counit.app X))),
         counitR adj_g (adj_f.counit.app X),
         ← CX.comp_assoc (adj_g.counit.app (f_shriek.obj (f_upper.obj X))), Tγ,
         CX.comp_assoc (f_shriek.map (adj_g'.counit.app (f_upper.obj X))), α.hom_inv, CX.comp_id]
      rfl
    have natν : ∀ {X Y : CX.Obj} (k : CX.Hom X Y),
        CY'.comp ((compFunctor g'_inv f_upper).map k) (ν X) =
          CY'.comp (ν Y) ((compFunctor f'_upper g_inv).map k) := by
      intro X Y k
      have e1 : CY'.comp ((compFunctor g'_inv f_upper).map k) (ν X)
          = CY'.comp (CY'.comp (ν Y) (μ.app Y))
              (CY'.comp ((compFunctor g'_inv f_upper).map k) (ν X)) := by
        rewrite (config := { transparency := .default }) [hII Y, CY'.id_comp]
        rfl
      have e2 : CY'.comp (CY'.comp (ν Y) (μ.app Y))
              (CY'.comp ((compFunctor g'_inv f_upper).map k) (ν X)) =
          CY'.comp (ν Y) (CY'.comp (CY'.comp ((compFunctor f'_upper g_inv).map k) (μ.app X))
              (ν X)) := by
        rewrite (config := { transparency := .default })
          [CY'.comp_assoc (ν Y), ← CY'.comp_assoc (μ.app Y), ← μ.naturality k]
        rfl
      have e3 : CY'.comp (ν Y) (CY'.comp (CY'.comp ((compFunctor f'_upper g_inv).map k) (μ.app X))
              (ν X)) = CY'.comp (ν Y) ((compFunctor f'_upper g_inv).map k) := by
        rewrite (config := { transparency := .default })
          [CY'.comp_assoc ((compFunctor f'_upper g_inv).map k), hI X, CY'.comp_id]
        rfl
      exact e1.trans (e2.trans e3)
    have canon : ∀ X, ksMorphismApp adj_f adj_f' γ X =
        canonicalRightMateApp adj_f adj_f' adj_g adj_g' α.hom X := by
      intro X
      unfold ksMorphismApp canonicalRightMateApp
      rw [hγ]
      unfold bcBaseChangeApp
      rewrite (config := { transparency := .default })
        [f'_upper.map_comp (g_inv.map (f_shriek.map (adj_g'.counit.app (f_upper.obj X)))),
         f'_upper.map_comp (g_inv.map (α.hom.app (g'_inv.obj (f_upper.obj X)))),
         CY'.comp_assoc (f'_upper.map (g_inv.map (f_shriek.map (adj_g'.counit.app (f_upper.obj X))))),
         CY'.comp_assoc (f'_upper.map (g_inv.map (α.hom.app (g'_inv.obj (f_upper.obj X))))),
         g_inv.map_comp (adj_f.counit.app X),
         f'_upper.map_comp (g_inv.map (adj_f.counit.app X)),
         CY'.comp_assoc (f'_upper.map (g_inv.map (adj_f.counit.app X)))]
      rfl
    exact ⟨γ, ⟨μ, ⟨ν, natν⟩, hII, hI⟩, hγ, hμ, canon⟩
  have compAdj : ∀ {C D E : Cat} {L1 : Functor D C} {R1 : Functor C D} {L2 : Functor E D}
      {R2 : Functor D E} (a1 : Adjunction L1 R1) (a2 : Adjunction L2 R2),
      ∃ a : Adjunction (compFunctor L1 L2) (compFunctor R2 R1),
        (∀ Z, a.unit.app Z = E.comp (R2.map (a1.unit.app (L2.obj Z))) (a2.unit.app Z)) ∧
        (∀ X, a.counit.app X = C.comp (a1.counit.app X) (L1.map (a2.counit.app (R1.obj X)))) := by
    intro C D E L1 R1 L2 R2 a1 a2
    refine ⟨{ unit := ⟨fun Z => E.comp (R2.map (a1.unit.app (L2.obj Z))) (a2.unit.app Z),
                fun {Z1 Z2} k => ?_⟩
              counit := ⟨fun X => C.comp (a1.counit.app X) (L1.map (a2.counit.app (R1.obj X))),
                fun {X1 X2} k => ?_⟩
              left_triangle := fun Z => ?_
              right_triangle := fun X => ?_ }, fun _ => rfl, fun _ => rfl⟩
    · rewrite (config := { transparency := .default })
        [← E.comp_assoc, ← R2.map_comp, a1.unit.naturality (L2.map k), R2.map_comp, E.comp_assoc,
          a2.unit.naturality k, ← E.comp_assoc]
      rfl
    · rewrite (config := { transparency := .default })
        [← C.comp_assoc, a1.counit.naturality k, C.comp_assoc, ← L1.map_comp,
          a2.counit.naturality (R1.map k), L1.map_comp, ← C.comp_assoc]
      rfl
    · show C.comp (C.comp (a1.counit.app (L1.obj (L2.obj Z)))
          (L1.map (a2.counit.app (R1.obj (L1.obj (L2.obj Z))))))
          (L1.map (L2.map (E.comp (R2.map (a1.unit.app (L2.obj Z))) (a2.unit.app Z)))) =
        C.id (L1.obj (L2.obj Z))
      rewrite (config := { transparency := .default })
        [C.comp_assoc, ← L1.map_comp, L2.map_comp, ← D.comp_assoc (a2.counit.app _),
          ← a2.counit.naturality (a1.unit.app (L2.obj Z)), D.comp_assoc, a2.left_triangle,
          D.comp_id, a1.left_triangle]
      rfl
    · show E.comp (R2.map (R1.map (C.comp (a1.counit.app X) (L1.map (a2.counit.app (R1.obj X))))))
          (E.comp (R2.map (a1.unit.app (L2.obj (R2.obj (R1.obj X)))))
            (a2.unit.app (R2.obj (R1.obj X)))) = E.id (R2.obj (R1.obj X))
      rewrite (config := { transparency := .default })
        [R1.map_comp, R2.map_comp, E.comp_assoc,
          ← E.comp_assoc (R2.map (R1.map (L1.map (a2.counit.app (R1.obj X))))),
          ← R2.map_comp (R1.map (L1.map (a2.counit.app (R1.obj X)))),
          a1.unit.naturality (a2.counit.app (R1.obj X)), R2.map_comp, E.comp_assoc,
          a2.right_triangle, E.comp_id, ← R2.map_comp, a1.right_triangle, R2.map_id]
      rfl
  have P4 : ∀ {CX CY CZ CX' CY' CZ' : Cat}
      {f_shriek : Functor CY CX} {f_upper : Functor CX CY}
      (adj_f : Adjunction f_shriek f_upper)
      {h_shriek : Functor CZ CY} {h_upper : Functor CY CZ}
      (adj_h : Adjunction h_shriek h_upper)
      {f'_shriek : Functor CY' CX'} {f'_upper : Functor CX' CY'}
      (adj_f' : Adjunction f'_shriek f'_upper)
      {h'_shriek : Functor CZ' CY'} {h'_upper : Functor CY' CZ'}
      (adj_h' : Adjunction h'_shriek h'_upper)
      {g_inv : Functor CX CX'} {g'_inv : Functor CY CY'} {g''_inv : Functor CZ CZ'}
      (γ_f : NatTrans (compFunctor f'_shriek g'_inv) (compFunctor g_inv f_shriek))
      (γ_h : NatTrans (compFunctor h'_shriek g''_inv) (compFunctor g'_inv h_shriek)),
      ∃ (adj_fh : Adjunction (compFunctor f_shriek h_shriek) (compFunctor h_upper f_upper))
        (adj_f'h' : Adjunction (compFunctor f'_shriek h'_shriek) (compFunctor h'_upper f'_upper))
        (γ_fh : NatTrans (compFunctor (compFunctor f'_shriek h'_shriek) g''_inv)
          (compFunctor g_inv (compFunctor f_shriek h_shriek))),
        (∀ Z, γ_fh.app Z =
          CX'.comp (γ_f.app (h_shriek.obj Z)) (f'_shriek.map (γ_h.app Z))) ∧
        (∀ X, ksMorphismApp adj_fh adj_f'h' γ_fh X =
          CZ'.comp
            (h'_upper.map (ksMorphismApp adj_f adj_f' γ_f X))
            (ksMorphismApp adj_h adj_h' γ_h (f_upper.obj X))) := by
    intro CX CY CZ CX' CY' CZ' f_shriek f_upper adj_f h_shriek h_upper adj_h f'_shriek f'_upper
      adj_f' h'_shriek h'_upper adj_h' g_inv g'_inv g''_inv γ_f γ_h
    obtain ⟨adj_fh, -, hcfh⟩ := compAdj adj_f adj_h
    obtain ⟨adj_f'h', -, hcf'h'⟩ := compAdj adj_f' adj_h'
    obtain ⟨γfh, hγfh⟩ : ∃ γfh : NatTrans (compFunctor (compFunctor f'_shriek h'_shriek) g''_inv)
        (compFunctor g_inv (compFunctor f_shriek h_shriek)),
        ∀ Z, γfh.app Z = CX'.comp (γ_f.app (h_shriek.obj Z)) (f'_shriek.map (γ_h.app Z)) := by
      refine ⟨⟨fun Z => CX'.comp (γ_f.app (h_shriek.obj Z)) (f'_shriek.map (γ_h.app Z)),
        fun {Z1 Z2} k => ?_⟩, fun _ => rfl⟩
      rewrite (config := { transparency := .default })
        [← CX'.comp_assoc ((compFunctor g_inv (compFunctor f_shriek h_shriek)).map k),
         γ_f.naturality (h_shriek.map k), CX'.comp_assoc (γ_f.app (h_shriek.obj Z2)),
         ← f'_shriek.map_comp, γ_h.naturality k, f'_shriek.map_comp (γ_h.app Z2),
         ← CX'.comp_assoc (γ_f.app (h_shriek.obj Z2))]
      rfl
    refine ⟨adj_fh, adj_f'h', γfh, hγfh, fun X => ?_⟩
    apply transInj adj_f'h'
    rewrite (config := { transparency := .default })
      [Hb adj_fh adj_f'h' γfh X, hcfh X, hγfh, hcf'h' (g_inv.obj X),
       (compFunctor f'_shriek h'_shriek).map_comp (h'_upper.map (ksMorphismApp adj_f adj_f' γ_f X))
         (ksMorphismApp adj_h adj_h' γ_h (f_upper.obj X)),
       CX'.comp_assoc (adj_f'.counit.app (g_inv.obj X)),
       ← CX'.comp_assoc (f'_shriek.map (adj_h'.counit.app (f'_upper.obj (g_inv.obj X)))),
       ← f'_shriek.map_comp (adj_h'.counit.app (f'_upper.obj (g_inv.obj X))),
       ← adj_h'.counit.naturality (ksMorphismApp adj_f adj_f' γ_f X),
       f'_shriek.map_comp ((idFunctor CY').map (ksMorphismApp adj_f adj_f' γ_f X)),
       CX'.comp_assoc (f'_shriek.map ((idFunctor CY').map (ksMorphismApp adj_f adj_f' γ_f X))),
       ← f'_shriek.map_comp (adj_h'.counit.app (g'_inv.obj (f_upper.obj X))),
       Hb adj_h adj_h' γ_h (f_upper.obj X),
       f'_shriek.map_comp (g'_inv.map (adj_h.counit.app (f_upper.obj X))),
       ← CX'.comp_assoc (adj_f'.counit.app (g_inv.obj X))
         (f'_shriek.map (ksMorphismApp adj_f adj_f' γ_f X)),
       Hb adj_f adj_f' γ_f X,
       CX'.comp_assoc (g_inv.map (adj_f.counit.app X)) (γ_f.app (f_upper.obj X)),
       ← CX'.comp_assoc (γ_f.app (f_upper.obj X)),
       ← γ_f.naturality (adj_h.counit.app (f_upper.obj X)),
       CX'.comp_assoc ((compFunctor g_inv f_shriek).map (adj_h.counit.app (f_upper.obj X))),
       g_inv.map_comp (adj_f.counit.app X),
       CX'.comp_assoc (g_inv.map (adj_f.counit.app X))]
    rfl
  exact ⟨P1, P2, P3, P4⟩
