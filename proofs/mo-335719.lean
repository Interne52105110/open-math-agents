import OMAStatements.S_mo_335719
import Mathlib

/-!
Map a composition series, dropping zero images. Jordan-Holder uniqueness identifies all target factors. A Fourier equivalence gives a restriction with trivial kernel.
-/

open OMA.S_mo_335719 in
theorem OMA.solution : type_of% @OMA.S_mo_335719.main := by
  have transport (H : FiniteLengthHeart) {M N : H.Obj} {l : List H.Obj}
      (c : CompSeries H M l) (e : H.Iso M N) : CompSeries H N l := by
    cases c with
    | nil z => exact .nil (H.isZero_iso e z)
    | cons s a b => exact .cons s (H.ses_iso (H.iso_refl _) e (H.iso_refl _) a) b
  have simple (D : PerverseDerived) (K : D.DObj) (S : D.heart.Obj)
      (h : IsPervSubquot D K S) : IsSimple D.heart S := by
    obtain ⟨k,l,c,S',m,e⟩ := h
    have aux {M : D.heart.Obj} {t : List D.heart.Obj} (a : CompSeries D.heart M t)
        (b : List.Mem S' t) : IsSimple D.heart S' := by
      induction a with
      | nil => cases b
      | cons s _ _ ih =>
        cases b with
        | head => exact s
        | tail _ b => exact ih b
    have p := aux c m
    exact ⟨fun z => p.1 (D.heart.isZero_iso (D.heart.iso_symm e) z),
      fun A B a => p.2 A B (D.heart.ses_iso (D.heart.iso_refl _) (D.heart.iso_symm e)
        (D.heart.iso_refl _) a)⟩
  have result (X Y : PerverseDerived) (R : OpenRestriction X Y) (K : X.DObj)
      (T : Y.heart.Obj) : IsPervSubquot Y (R.jStarD K) T ↔
      ∃ S, IsPervSubquot X K S ∧ ¬ R.SupportedOnComplement S ∧ Y.heart.Iso (R.jStar S) T := by
    have zero {A} (z : X.heart.IsZero A) := (R.zero_iff_supp A).mpr (R.supp_of_zero A z)
    have map {M : X.heart.Obj} {l} (c : CompSeries X.heart M l) :
        ∃ t, CompSeries Y.heart (R.jStar M) t ∧
          (HasFactor Y.heart t T ↔ ∃ S, List.Mem S l ∧
            ¬ R.SupportedOnComplement S ∧ Y.heart.Iso (R.jStar S) T) := by
      induction c with
      | nil z =>
        refine ⟨[],.nil (zero z),?_⟩
        constructor
        · rintro ⟨_,m,_⟩; cases m
        · rintro ⟨_,m,_⟩; cases m
      | @cons A M S l s a _ ih =>
        obtain ⟨t,b,h⟩ := ih
        by_cases d : R.SupportedOnComplement S
        · refine ⟨t,transport _ b (Y.heart.ses_zero_right (R.exact a)
            ((R.zero_iff_supp _).mpr d)),?_⟩
          rw [h]
          constructor
          · rintro ⟨U,m,p⟩
            exact ⟨U,.tail _ m,p⟩
          · rintro ⟨U,m,n,e⟩
            cases m with
            | head => contradiction
            | tail _ m => exact ⟨U,m,n,e⟩
        · have q : IsSimple Y.heart (R.jStar S) := by
            refine ⟨fun z => d ((R.zero_iff_supp _).mp z),?_⟩
            intro B C u
            obtain ⟨B',C',v,e,f⟩ := R.lift_ses S B C u
            exact (s.2 _ _ v).imp (fun z => Y.heart.isZero_iso e (zero z))
              (fun z => Y.heart.isZero_iso f (zero z))
          refine ⟨_,.cons q (R.exact a) b,?_⟩
          constructor
          · rintro ⟨U,m,e⟩
            cases m with
            | head => exact ⟨S,.head _,d,e⟩
            | tail _ m =>
              obtain ⟨V,v,p⟩ := h.mp ⟨U,m,e⟩
              exact ⟨V,.tail _ v,p⟩
          · rintro ⟨U,m,n,e⟩
            cases m with
            | head => exact ⟨_,.head _,e⟩
            | tail _ m =>
              obtain ⟨V,v,p⟩ := h.mpr ⟨U,m,n,e⟩
              exact ⟨V,.tail _ v,p⟩
    constructor
    · rintro ⟨k,t,c,b⟩
      obtain ⟨l,a⟩ := X.finiteLength.1 (X.pH k K)
      obtain ⟨u,v,h⟩ := map a
      obtain ⟨S,m,p⟩ := h.mp ((Y.finiteLength.2 _ _ _ c (transport _ v (R.t_exact k K)) T).mp b)
      exact ⟨S,⟨k,l,a,S,m,X.heart.iso_refl _⟩,p⟩
    · rintro ⟨S,⟨k,l,c,U,m,e⟩,n,f⟩
      obtain ⟨t,b,h⟩ := map c
      refine ⟨k,t,transport _ b (R.t_exact k K),h.mpr ⟨U,m,?_,Y.heart.iso_trans (R.map_iso e) f⟩⟩
      exact fun d => n ((R.zero_iff_supp _).mp (Y.heart.isZero_iso (R.map_iso e)
        ((R.zero_iff_supp _).mpr d)))
  constructor
  · intro X Y R K
    exact ⟨fun S _ => R.zero_iff_supp S,
      fun S h n => (result X Y R K _).mpr ⟨S,h,n,Y.heart.iso_refl _⟩,
      fun T => (result X Y R K T).mp,
      fun S T s t n m => ⟨R.ic_unique S T (simple X K S s) (simple X K T t) n m,
        fun e => R.map_iso e⟩⟩
  · intro X Y F K
    let R : OpenRestriction X Y := {
      SupportedOnComplement := X.heart.IsZero
      jStarD := F.F_D
      jStar := F.F
      t_exact := F.t_exact
      map_iso := F.F_iso
      exact := F.F_exact
      zero_iff_supp := fun M => ⟨fun z => X.heart.isZero_iso (F.Finv_F M) (F.Finv_zero _ z),
        F.F_zero M⟩
      supp_of_zero := fun _ h => h
      lift_ses := fun M A B h => ⟨_,_,X.heart.ses_iso (X.heart.iso_refl _) (F.Finv_F M)
        (X.heart.iso_refl _) (F.Finv_exact h),F.F_Finv A,F.F_Finv B⟩
      ic_unique := fun A B _ _ _ _ e => X.heart.iso_trans (X.heart.iso_symm (F.Finv_F A))
        (X.heart.iso_trans (F.Finv_iso e) (F.Finv_F B)) }
    refine ⟨fun S h => (result X Y R K _).mpr ⟨S,h,(simple X K S h).1,Y.heart.iso_refl _⟩,?_,?_⟩
    · intro T h
      obtain ⟨S,a,_,b⟩ := (result X Y R K T).mp h
      exact ⟨S,a,b⟩
    · intro A B _ _
      exact ⟨fun e => X.heart.iso_trans (X.heart.iso_symm (F.Finv_F A))
        (X.heart.iso_trans (F.Finv_iso e) (F.Finv_F B)),fun e => F.F_iso e⟩