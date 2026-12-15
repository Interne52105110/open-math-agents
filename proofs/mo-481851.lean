import OMAStatements.S_mo_481851
import Mathlib

/-!
Compose pullback squares and cancel the outer square using its lifting property.
The two classifying maps are inverse up to homotopy by uniqueness.
-/

open OMA.S_mo_481851 in
theorem OMA.solution : type_of% @OMA.S_mo_481851.main := by
  intro d B Gr E V hb ht hg hs he hv
  obtain ⟨f,hf⟩ := (hv B hb ht E).1
  obtain ⟨g,hg'⟩ := (he Gr V).1
  have comp : ∀ {X Y Z : TopCat} {P : Principal d X} {Q : Principal d Y}
      {R : Principal d Z} {a : C(X,Y)} {b : C(Y,Z)},
      Pulls P Q a → Pulls Q R b → Pulls P R (b.comp a) := by
    rintro X Y Z P Q R a b ⟨F,hF,tF,iF,lF⟩ ⟨G,hG,tG,iG,lG⟩
    refine ⟨G.comp F, fun p => (hG _).trans (congrArg b (hF p)),
      fun p u => (congrArg G (tF p u)).trans (tG _ u), ?_, ?_⟩
    · intro p q hp hx
      exact iF p q hp (iG _ _ (by rw [hF,hF,hp]) hx)
    · intro T u v h
      obtain ⟨w,hw,hw'⟩ := lG T (a.comp u) v h
      obtain ⟨c,hc,hc'⟩ := lF T u w hw
      exact ⟨c,hc,fun t => (congrArg G (hc' t)).trans (hw' t)⟩
  have ident : ∀ {X : TopCat} (P : Principal d X), Pulls P P (ContinuousMap.id X) := by
    intro X P
    exact ⟨ContinuousMap.id _, fun _ => rfl, fun _ _ => rfl, fun _ _ _ h => h,
      fun _ _ b h => ⟨b,h,fun _ => rfl⟩⟩
  have left := ((he B E).2 _ (ContinuousMap.id B) (comp hf hg')).mp (ident E)
  have right := ((hv Gr hg hs V).2 _ (ContinuousMap.id Gr) (comp hg' hf)).mp (ident V)
  refine ⟨⟨f,g,left,right⟩,hf,hg',?_,?_⟩
  · intro X P
    obtain ⟨a,ha⟩ := (he X P).1
    refine ⟨⟨_,comp ha hf⟩, ?_⟩
    intro u v hu
    constructor
    · intro hv'
      have h := ((he X P).2 _ _ (comp hu hg')).mp (comp hv' hg')
      exact (show u.Homotopic (f.comp (g.comp u)) from (right.comp (.refl u)).symm).trans
        ((ContinuousMap.Homotopic.comp (.refl f) h).trans (right.comp (.refl v)))
    · intro h
      have hh := ((he X P).2 _ (g.comp v) (comp hu hg')).mpr (ContinuousMap.Homotopic.comp (.refl g) h)
      obtain ⟨F,hF,tF,iF,lF⟩ := hh
      obtain ⟨G,hG,tG,iG,lG⟩ := hg'
      obtain ⟨A,hA,hA'⟩ := lG P.total (v.comp P.proj) F hF
      refine ⟨A,hA,?_,?_,?_⟩
      · intro p a
        apply iG
        · rw [hA,V.proj_act,hA]
          exact congrArg v (P.proj_act p a)
        · rw [hA',tG,hA',tF]
      · intro p q hp hx
        exact iF p q hp (by rw [← hA', ← hA', hx])
      · intro T a b h
        obtain ⟨c,hc,hc'⟩ := lF T a (G.comp b) (fun t => (hG _).trans (congrArg g (h t)))
        refine ⟨c,hc,fun t => iG _ _ ?_ ((hA' _).trans (hc' t))⟩
        exact (hA _).trans ((congrArg v (hc t)).trans (h t).symm)
  · intro X P a
    exact ⟨fun h => comp h hf, fun h =>
      ((he X P).2 _ a (comp h hg')).mpr (left.comp (.refl a))⟩
