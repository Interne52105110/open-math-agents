import OMAStatements.S_mo_370198
import Mathlib

/-!
Glue sections supported at the closed point to zero on its complement.
Global injectivity then makes multiplication by s injective on those sections,
whereas localization makes a power of s annihilate the image of the torsion.
-/

open TopCat TopologicalSpace CategoryTheory Opposite AlgebraicGeometry in
theorem OMA.solution : type_of% @OMA.S_mo_370198.main := by
  intro Y E F G a d y hc U _ hy s hs ha frame hd hq T j hj ht hoff hin
  let V : Y.Opens := ⟨{y}ᶜ, hc.isOpen_compl⟩
  let inc (W : Y.Opens) : W ⟶ ⊤ := homOfLE le_top
  have glue (M : Y.Modules) (W : Y.Opens) (hw : y ∈ W) (x : Γ(M, W))
      (h : ∀ (A : Y.Opens) (i : A ⟶ W), y ∉ A → M.presheaf.map i.op x = 0) :
      ∃ t : Γ(M, ⊤), M.presheaf.map (inc W).op t = x ∧
        M.presheaf.map (inc V).op t = 0 := by
    let B : Bool → Y.Opens := fun b => cond b W V
    let f : ∀ b, Γ(M, B b) := fun b => by
      cases b
      · exact 0
      · exact x
    have cov : (⊤ : Y.Opens) ≤ iSup B := by
      intro p _
      by_cases hp : p = y
      · exact (le_iSup B true : B true ≤ iSup B) (hp.symm ▸ hw : p ∈ W)
      · exact (le_iSup B false : B false ≤ iSup B) (show p ∈ V from hp)
    let L : Sheaf Ab Y := ⟨M.presheaf, M.isSheaf⟩
    have compat : M.presheaf.IsCompatible B f := by
      intro b c
      cases b <;> cases c
      · rfl
      · change M.presheaf.map _ (0 : Γ(M, V)) = M.presheaf.map _ x
        rw [map_zero]
        exact (h (V ⊓ W) (Opens.infLERight V W) (fun h' => h'.1 rfl)).symm
      · change M.presheaf.map _ x = M.presheaf.map _ (0 : Γ(M, V))
        rw [map_zero]
        exact h (W ⊓ V) (Opens.infLELeft W V) (fun h' => h'.2 rfl)
      · rfl
    obtain ⟨t, ht', -⟩ := L.existsUnique_gluing' B ⊤ (fun b => inc (B b)) cov f compat
    exact ⟨t, ht' true, ht' false⟩
  have away (W : Y.Opens) (hw : y ∉ W) (x : Γ(T, W)) : x = 0 := by
    refine TopCat.Presheaf.section_ext (⟨T.presheaf, T.isSheaf⟩ : Sheaf Ab Y) W x 0 ?_
    intro p hp
    exact (hoff p (fun e => hw (e ▸ hp))).elim _ _
  have nat (M N : Y.Modules) (g : M ⟶ N) {A B : Y.Opens} (i : A ⟶ B) (x : Γ(M, B)) :
      N.presheaf.map i.op (g.app B x) = g.app A (M.presheaf.map i.op x) :=
    (ConcreteCategory.congr_hom (g.mapPresheaf.naturality i.op) x).symm
  obtain ⟨v, hv⟩ := exists_ne (0 : T.presheaf.stalk y)
  obtain ⟨W, hw, x, hx⟩ := T.presheaf.exists_germ_eq v
  obtain ⟨t, htx, -⟩ := glue T W hw x (fun A _ h => away A h _)
  let u := T.presheaf.map (inc U).op t
  have hu : u ≠ 0 := by
    intro e
    apply hv
    rw [← hx, ← htx, T.presheaf.germ_res_apply, ← T.presheaf.germ_res_apply (inc U) y hy t]
    change T.presheaf.germ U y hy u = 0
    rw [e, map_zero]
  let z : Γ(F, U) := a.app U (j.app U u)
  have hz (A : Y.Opens) (i : A ⟶ U) (h : y ∉ A) : F.presheaf.map i.op z = 0 := by
    unfold z
    rw [nat, nat, away A h (T.presheaf.map i.op u), map_zero, map_zero]
  obtain ⟨e, he⟩ := hq s
  have loc : LocalizedModule.mkLinearMap (Submonoid.powers s) Γ(F, U) z = 0 := by
    rw [← he, hz _ _ hs, map_zero]
  obtain ⟨⟨_, n, rfl⟩, hn⟩ := (IsLocalizedModule.eq_zero_iff (Submonoid.powers s)
    (LocalizedModule.mkLinearMap (Submonoid.powers s) Γ(F, U))).mp loc
  change s ^ n • z = 0 at hn
  have kill : z = 0 := by
    induction n with
    | zero => simpa using hn
    | succ n ih =>
      apply ih
      obtain ⟨w, hwU, hwV⟩ := glue F U hy (s ^ n • z) (by
        intro A i h
        rw [Scheme.Modules.map_smul, hz A i h, smul_zero])
      have dw : d.app ⊤ w = 0 := by
        refine TopCat.Presheaf.section_ext (⟨G.presheaf, G.isSheaf⟩ : Sheaf Ab Y) ⊤ _ _ ?_
        intro p hp
        change G.presheaf.germ ⊤ p hp (d.app ⊤ w) = G.presheaf.germ ⊤ p hp 0
        by_cases h : p = y
        · subst p
          have hzero : (d.app U).hom (s ^ n • z) = 0 := by
            apply frame.injective
            rw [hd, map_zero, ← mul_smul, ← pow_succ']
            exact hn
          rw [← G.presheaf.germ_res_apply (inc U) y hy (d.app ⊤ w), nat, hwU]
          change G.presheaf.germ U y hy ((d.app U).hom _) = _
          rw [hzero, map_zero, map_zero]
        · rw [← G.presheaf.germ_res_apply (inc V) p (show p ∈ V from h) (d.app ⊤ w),
              nat, hwV, map_zero, map_zero, map_zero]
      have wz : w = 0 := hin (dw.trans (map_zero (d.app ⊤).hom).symm)
      rw [← hwU, wz, map_zero]
  exact hu (hj ((ha (kill.trans (map_zero (a.app U).hom).symm)).trans
    (map_zero (j.app U).hom).symm))
