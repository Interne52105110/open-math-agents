import OMAStatements.S_mo_364205
import Mathlib

/-!
Orthogonality is vanishing of the sum over every sufficiently large finite set.
This makes invariance under constant shifts immediate from reciprocity.
For the examples use a singleton place and integer groups with zero localization.
-/

open OMA.S_mo_364205 in
theorem OMA.solution : type_of% @OMA.S_mo_364205.main := by
  classical
  have core : part1_brauer_manin_fundamentals := by
    intro D S
    let _ : Add D.QZt := ⟨D.QmodZ.add⟩
    let _ : Neg D.QZt := ⟨D.QmodZ.neg⟩
    let _ : Zero D.QZt := ⟨D.QmodZ.zero⟩
    let _ : AddCommGroup D.QZt :=
      { AddGroup.ofLeftAxioms D.QmodZ.add_assoc D.QmodZ.zero_add D.QmodZ.add_left_neg with
        add_comm := D.QmodZ.add_comm }
    let val (P : AdelicPt D S) (A : S.BrVt) (v : D.Place) :=
      (D.inv v).toFun (S.eval v A (P.val v))
    have conv (f : D.Place → D.QZt) (L : List D.Place) (h : L.Nodup) :
        listSum D.QmodZ L f = ∑ v ∈ L.toFinset, f v := by
      induction L with
      | nil => exact (Finset.sum_empty).symm
      | cons a l ih =>
        rw [List.nodup_cons] at h
        rw [listSum, ih h.2, List.toFinset_cons, Finset.sum_insert (by simpa using h.1)]
        rfl
    have orth (P : AdelicPt D S) (A : S.BrVt) :
        BrauerOrthogonal D S A P ↔
          ∃ T : Finset D.Place, ∀ U : Finset D.Place, T ⊆ U → ∑ v ∈ U, val P A v = 0 := by
      constructor
      · intro h
        obtain ⟨L,hl,hf⟩ := S.eval_fin_supp A P
        refine ⟨L.toFinset, fun U hu => ?_⟩
        have hh := h U.toList (Finset.nodup_toList _) (fun v hv => hf v (fun hv' =>
          hv (Finset.mem_toList.mpr (hu (List.mem_toFinset.mpr hv')))))
        rw [conv _ _ U.nodup_toList, Finset.toList_toFinset] at hh
        exact hh
      · rintro ⟨T,ht⟩ L hl hf
        rw [conv _ _ hl]
        exact (Finset.sum_subset (show L.toFinset ⊆ L.toFinset ∪ T from Finset.subset_union_left)
          (fun v _ hv => hf v (by simpa using hv))).trans
            (ht _ Finset.subset_union_right)
    have reci (P : AdelicPt D S) (A : S.BrVt) (a : D.BrKt)
        (ha : ∀ v, S.eval v A (P.val v) = (D.loc v).toFun a) : BrauerOrthogonal D S A P := by
      obtain ⟨L,hl,hf,hs⟩ := D.global_reciprocity a
      rw [conv _ _ hl] at hs
      apply (orth P A).mpr
      refine ⟨L.toFinset, fun U hu => ?_⟩
      simp only [val, ha]
      exact (Finset.sum_subset hu (fun v _ hv => hf v (by simpa using hv))).symm.trans hs
    have diag (P : S.RatPt) : InBrauerManinSet D S (diagAdelic D S P) := by
      intro A
      obtain ⟨a,ha⟩ := S.eval_rat A P
      exact reci _ _ a ha
    have const (P : AdelicPt D S) (A : S.BrVt) (h : IsConstantBrauer D S A) :
        BrauerOrthogonal D S A P := by
      obtain ⟨a,rfl⟩ := h
      exact reci P _ a (fun v => S.eval_const v a _)
    have shift (P : AdelicPt D S) (A B : S.BrVt)
        (h : IsConstantBrauer D S (S.BrV.sub A B)) :
        BrauerOrthogonal D S A P ↔ BrauerOrthogonal D S B P := by
      obtain ⟨T,ht⟩ := (orth _ _).mp (const P _ h)
      have eq (U : Finset D.Place) (hu : T ⊆ U) :
          ∑ v ∈ U, val P A v = ∑ v ∈ U, val P B v := by
        have he : S.BrV.add B (S.BrV.sub A B) = A := by
          rw [S.BrV.add_comm, AbGroup.sub, S.BrV.add_assoc, S.BrV.add_left_neg,
            S.BrV.add_comm, S.BrV.zero_add]
        calc
          _ = ∑ v ∈ U, (val P B v + val P (S.BrV.sub A B) v) := by
            apply Finset.sum_congr rfl
            intro v _
            conv => lhs; rw [← he]
            unfold val
            rw [S.eval_add, (D.inv v).map_add]
            rfl
          _ = _ := by rw [Finset.sum_add_distrib, ht U hu, add_zero]
      rw [orth, orth]
      constructor
      · rintro ⟨L,hl⟩
        exact ⟨T ∪ L, fun U hu => (eq U (Finset.union_subset_iff.mp hu).1).symm.trans
          (hl U (Finset.union_subset_iff.mp hu).2)⟩
      · rintro ⟨L,hl⟩
        exact ⟨T ∪ L, fun U hu => (eq U (Finset.union_subset_iff.mp hu).1).trans
          (hl U (Finset.union_subset_iff.mp hu).2)⟩
    exact ⟨diag, fun h p => h _ (diag p), const, shift, fun h p a => const p a (h a)⟩
  refine ⟨core, ?_, ?_⟩
  · intro D S hall hc v w p q hvw hi hne
    let r : ∀ i, S.LocPt i := fun i => if i = w then S.embed i q else S.embed i p
    refine ⟨⟨r,hall r⟩, (core D S).2.2.2.2 hc _, ?_⟩
    intro t he
    have hh (i : D.Place) : S.embed i t = r i := congrArg (fun z : AdelicPt D S => z.val i) he
    have ht : t = p := hi _ _ (by simpa [r,hvw] using hh v)
    subst t
    exact hne (by simpa [r] using hh w)
  · let Z : AbGroup ℤ := ⟨0, (· + ·), Neg.neg, add_assoc, zero_add, neg_add_cancel, add_comm⟩
    let D : BrauerReciprocityData :=
      { Place := Unit
        decPlace := inferInstance
        BrKt := ℤ
        BrK := Z
        BrKv := fun _ => ℤ
        BrKvGrp := fun _ => Z
        QZt := ℤ
        QmodZ := Z
        loc := fun _ => ⟨fun _ => 0, fun _ _ => rfl⟩
        inv := fun _ => ⟨id, fun _ _ => rfl⟩
        global_reciprocity := fun _ => ⟨[], List.nodup_nil, fun _ _ => rfl, rfl⟩ }
    constructor
    · let f : PythagoreanTriple → ℚ × ℚ := fun p =>
        ((p.x : ℚ) / p.z, (p.y : ℚ) / p.z)
      let S : BrauerManinSystem D :=
        { RatPt := Set.range f
          LocPt := fun _ => Bool
          embed := fun _ _ => false
          isAdelic := fun _ => True
          diag_adelic := fun _ => trivial
          BrVt := ℤ
          BrV := Z
          constMap := ⟨id, fun _ _ => rfl⟩
          eval := fun _ _ _ => 0
          eval_add := fun _ _ _ _ => rfl
          eval_const := fun _ _ _ => rfl
          eval_rat := fun _ _ => ⟨0, fun _ => rfl⟩
          eval_fin_supp := fun _ _ => ⟨[],List.nodup_nil,fun _ _ => rfl⟩ }
      have hc : ∀ A, IsConstantBrauer D S A := fun A => ⟨A,rfl⟩
      have ha := (core D S).2.2.2.2 hc
      refine ⟨D,S,fun p => ⟨f p,p,rfl⟩,?_,?_,⟨1,by decide⟩,hc,ha,
        ⟨⟨fun _ => true,trivial⟩,ha _,?_⟩⟩
      · intro p q
        change (⟨f p,p,rfl⟩ : Set.range f) = ⟨f q,q,rfl⟩ ↔ _
        have hp : (p.z : ℚ) ≠ 0 := by exact_mod_cast p.z_ne_zero
        have hq : (q.z : ℚ) ≠ 0 := by exact_mod_cast q.z_ne_zero
        refine Iff.trans (b := f p = f q) ⟨fun h => congrArg Subtype.val h, fun h => Subtype.ext h⟩ ?_
        unfold f
        rw [Prod.mk.injEq, div_eq_div_iff hp hq, div_eq_div_iff hp hq]
        norm_cast
      · rintro ⟨_,p,rfl⟩
        exact ⟨p,rfl⟩
      · intro t h
        have hf : false = true := congrArg (fun z : AdelicPt D S => z.val ()) h
        contradiction
    · let S : BrauerManinSystem D :=
        { RatPt := Empty
          LocPt := fun _ => Unit
          embed := fun _ => Empty.elim
          isAdelic := fun _ => True
          diag_adelic := fun _ => trivial
          BrVt := ℤ
          BrV := Z
          constMap := ⟨fun _ => 0, fun _ _ => rfl⟩
          eval := fun _ a _ => a
          eval_add := fun _ _ _ _ => rfl
          eval_const := fun _ _ _ => rfl
          eval_rat := fun _ p => Empty.elim p
          eval_fin_supp := fun _ _ => ⟨[()], by simp, fun v hv => (hv (by cases v; simp)).elim⟩ }
      refine ⟨D,S,⟨⟨fun _ => (),trivial⟩⟩,⟨1,?_⟩,?_,Empty.elim⟩
      · rintro ⟨a,ha⟩
        exact zero_ne_one (α := ℤ) ha
      · intro p h
        have hh := h 1 [()] (by simp) (fun v hv => (hv (by cases v; simp)).elim)
        exact one_ne_zero (α := ℤ) hh
