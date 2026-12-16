import OMAStatements.S_mo_142539
import Mathlib

/-!
Pair the two orders of omitting vertices. A repeated vertex leaves only
two cancelling faces. Apply this argument again to each horizontal row.
For the example adjoin a fixed point to each ordinal and freely linearize.
-/

open OMA.S_mo_142539 in
theorem OMA.solution : type_of% @OMA.S_mo_142539.main := by
  classical
  let inst : ∀ G : AbGroup, AddCommGroup G.Carrier := fun G =>
    let _ : Zero G.Carrier := ⟨G.zero⟩
    let _ : Add G.Carrier := ⟨G.add⟩
    let _ : Neg G.Carrier := ⟨G.neg⟩
    { add := G.add, neg := G.neg, zero := G.zero
      add_assoc := G.add_assoc, add_comm := G.add_comm
      zero_add := G.zero_add, add_zero := fun x => (G.add_comm _ _).trans (G.zero_add x)
      neg_add_cancel := G.neg_add_cancel
      nsmul := nsmulRec, zsmul := zsmulRec }
  have fs (G : AbGroup) (n) (f : Fin n → G.Carrier) : finSum G n f = ∑ i, f i := by
    induction n with
    | zero => simp [finSum]; rfl
    | succ n ih =>
      rw [finSum, ih, Fin.sum_univ_castSucc]
      rfl
  have alt (G : AbGroup) (n) (f : Fin n → G.Carrier) :
      altSum G n f = ∑ i, if i.val % 2 = 0 then f i else -f i :=
    fs G n _
  have amap (G H : AbGroup) (u : G.Carrier → H.Carrier)
      (hz : u G.zero = H.zero) (ha : ∀ x y, u (G.add x y) = H.add (u x) (u y))
      (n) (f : Fin n → G.Carrier) :
      u (altSum G n f) = altSum H n (fun i => u (f i)) := by
    let v : G.Carrier →+ H.Carrier := ⟨⟨u, hz⟩, ha⟩
    rw [alt, alt]
    change v _ = _
    rw [map_sum]
    apply Finset.sum_congr rfl
    intro i _
    split
    · rfl
    · exact map_neg v _
  have az (G : AbGroup) (n) : altSum G n (fun _ => G.zero) = G.zero := by
    rw [alt]
    apply Finset.sum_eq_zero
    intro i _
    split
    · rfl
    · exact neg_zero
  have dext {m n} {a b : DeltaHom m n} (h : ∀ i, (a.fn i).val = (b.fn i).val) : a = b := by
    have e : a.fn = b.fn := funext fun i => Fin.ext (h i)
    cases a
    cases b
    congr
  have cf (n) (i : Fin (n+2)) (x : Fin (n+1)) :
      ((coface n i).fn x).val = if x.val < i.val then x.val else x.val+1 := by
    unfold coface
    dsimp only
    split_ifs <;> rfl
  have pair (n) (i : Fin (n+3)) (j : Fin (n+2)) (h : i.val ≤ j.val) :
      DeltaHom.comp (coface (n+1) i) (coface n j) =
      DeltaHom.comp (coface (n+1) j.succ) (coface n ⟨i.val, by omega⟩) := by
    apply dext
    intro x
    simp only [DeltaHom.comp, cf, Fin.val_succ]
    split_ifs <;> omega
  have dg (n) (i : Fin (n+1)) : IsDegenerate (codegen n i) := by
    refine ⟨i, Fin.ext ?_⟩
    simp [codegen]
  have vanish (A : CosimplicialAb) (k) (a : (A.obj k).Carrier)
      (ha : IsNormalisedCochain A k a) (m) (α : DeltaHom k m) (h : IsDegenerate α) :
      A.map α a = (A.obj m).zero := by
    obtain ⟨i, hi⟩ := h
    cases k with
    | zero => exact Fin.elim0 i
    | succ k =>
      have e : α = DeltaHom.comp (DeltaHom.comp α (coface k i.succ)) (codegen k i) := by
        apply dext
        intro x
        change (α.fn x).val = (α.fn ((coface k i.succ).fn ((codegen k i).fn x))).val
        by_cases hx : x.val = i.val + 1
        · rw [show x = i.succ from Fin.ext hx] 
          apply congrArg Fin.val
          refine hi.symm.trans (congrArg α.fn (Fin.ext ?_))
          simp [cf, codegen]
        · apply congrArg Fin.val
          apply congrArg α.fn
          apply Fin.ext
          rw [cf]
          simp only [codegen, Fin.val_succ]
          split <;> simp only <;> split <;> omega
      rw [e, A.map_comp, show A.map (codegen k i) a = _ from ha i, A.map_zero]
  have tod (A : CosimplicialAb) (k) (Φ : TotCochain A k) (m) (α : DeltaHom (k+1) m)
      (h : IsDegenerate α) : totDiffEval A Φ m α = (A.obj m).zero := by
    obtain ⟨i, hi⟩ := h
    let f := fun j => Φ.eval m (DeltaHom.comp α (coface k j))
    let l : Fin (k+2) := i.castSucc
    have eq : f l = f i.succ := by
      apply congrArg (Φ.eval m)
      apply dext
      intro x
      apply congrArg Fin.val
      by_cases hx : x.val = i.val
      · refine (congrArg α.fn (Fin.ext ?_)).trans (hi.symm.trans (congrArg α.fn (Fin.ext ?_))) <;>
          simp [cf, l, hx]
      · apply congrArg α.fn
        apply Fin.ext
        simp only [cf, l, Fin.val_castSucc, Fin.val_succ]
        split_ifs <;> omega
    have rest (j : Fin (k+2)) (hj : j ∉ ({l,i.succ} : Finset _)) : f j = 0 := by
      simp only [Finset.mem_insert, Finset.mem_singleton, l, Fin.ext_iff,
        Fin.val_castSucc, Fin.val_succ] at hj
      apply Φ.vanish_degen
      by_cases e : j.val < i.val
      · refine ⟨⟨i.val-1, by omega⟩, ?_⟩
        refine (congrArg α.fn (Fin.ext ?_)).trans (hi.trans (congrArg α.fn (Fin.ext ?_))) <;>
          simp only [cf] <;> split <;> omega
      · refine ⟨⟨i.val, by omega⟩, ?_⟩
        refine (congrArg α.fn (Fin.ext ?_)).trans (hi.trans (congrArg α.fn (Fin.ext ?_))) <;>
          simp only [cf] <;> split <;> omega
    change altSum _ _ f = 0
    rw [alt, ← Finset.sum_subset (Finset.subset_univ {l,i.succ})
      (fun j _ hj => by simp [rest j hj]),
      Finset.sum_pair (show l ≠ i.succ by simp [l, Fin.ext_iff]), eq]
    simp only [l, Fin.val_castSucc, Fin.val_succ]
    split_ifs <;> try omega
    all_goals simp
  let ofN (A : CosimplicialAb) (k) (a : NormCochain A k) : TotCochain A k :=
    ⟨fun _ α => A.map α a.val, vanish A k a.val a.property, fun γ α => A.map_comp γ α _⟩
  have norm (A : CosimplicialAb) (k) (a) (ha : IsNormalisedCochain A k a) :
      IsNormalisedCochain A (k+1) (cochainDiff A k a) := by
    intro i
    unfold cochainDiff
    rw [amap _ _ _ (A.map_zero _) (A.map_add _)]
    simp only [← A.map_comp]
    exact tod A k (ofN A k ⟨a,ha⟩) k _ (dg k i)
  have sq (A : CosimplicialAb) (k) (a) :
      cochainDiff A (k+1) (cochainDiff A k a) = (A.obj (k+2)).zero := by
    clear norm tod ofN vanish dg dext cf az fs
    unfold cochainDiff
    simp only [amap _ _ _ (A.map_zero _) (A.map_add _), ← A.map_comp]
    simp only [alt,
      ← Finset.sum_neg_distrib, ← Finset.sum_ite_irrel]
    let t (x : Fin (k+3) × Fin (k+2)) : Fin (k+3) × Fin (k+2) :=
      if h : x.1.val ≤ x.2.val then (x.2.succ, ⟨x.1.val, by omega⟩)
      else (x.2.castSucc, ⟨x.1.val-1, by omega⟩)
    rw [← Fintype.sum_prod_type']
    refine Finset.sum_ninvolution t ?_ ?_ (fun _ => Finset.mem_univ _) ?_
    · rintro ⟨i,j⟩
      by_cases h : i.val ≤ j.val
      · simp only [t, dif_pos h, ← pair k i j h, Fin.val_succ]
        split_ifs <;> try omega
        all_goals simp
      · let r : Fin (k+2) := ⟨i.val-1, by omega⟩
        have e := pair k j.castSucc r (by simp [r]; omega)
        rw [show r.succ = i by ext; simp [r]; omega] at e
        unfold r at e
        simp only [t, dif_neg h, e, Fin.val_castSucc]
        split_ifs <;> try omega
        all_goals simp
    · rintro ⟨i,j⟩ _ he
      have hh := congrArg (fun x => x.1.val) he
      simp only [t] at hh
      split at hh <;> dsimp at hh <;> omega
    · rintro ⟨i,j⟩
      apply Prod.ext <;> apply Fin.ext <;> simp only [t] <;> split <;>
        dsimp <;> split <;>
        dsimp <;> omega
  clear fs cf dext
  refine ⟨fun A => ⟨norm A, sq A, fun k Φ => ⟨tod A k Φ, ?_⟩, ?_⟩, ?_, ?_, ?_⟩
  · intro m n γ α
    unfold totDiffEval
    rw [amap _ _ _ (A.map_zero _) (A.map_add _)]
    exact congrArg (altSum _ _) (funext fun i => Φ.natural γ (DeltaHom.comp α (coface k i)))
  · intro k
    let toN (Φ : TotCochain A k) : NormCochain A k := ⟨Φ.eval k (DeltaHom.id k), by
      cases k with
      | zero => trivial
      | succ k =>
        intro i
        rw [← Φ.natural]
        exact Φ.vanish_degen _ _ (dg k i)⟩
    refine ⟨toN, ofN A k, ?_, fun a => Subtype.ext (A.map_id k a.val), fun _ => rfl, ?_, ?_⟩
    · intro Φ
      have e : (ofN A k (toN Φ)).eval = Φ.eval :=
        funext fun _ => funext fun α => (Φ.natural α (DeltaHom.id k)).symm
      have ext (x y : TotCochain A k) (h : x.eval = y.eval) : x = y := by
        cases x
        cases y
        congr
      exact ext _ _ e
    · intro a b c h m α
      change A.map α c.val = _
      rw [h, A.map_add]
    · intro Φ
      exact congrArg (altSum _ _) (funext fun i => Φ.natural (coface k i) (DeltaHom.id k))
  · clear tod ofN vanish dg
    intro M
    let row (q) : CosimplicialAb :=
      ⟨fun p => M.obj p q, M.cmap, M.cmap_zero, M.cmap_add, fun p => M.cmap_id p q, M.cmap_comp⟩
    have comm (p) {q r} (β : DeltaHom r q) (x : (M.obj p q).Carrier) :
        M.smap β (hDiff M p q x) = hDiff M p r (M.smap β x) := by
      unfold hDiff
      rw [amap _ _ _ (M.smap_zero _) (M.smap_add _)]
      simp only [M.cmap_smap]
    refine ⟨fun _ _ => ⟨fun x => ⟨x.val,x.property.symm⟩, fun x => ⟨x.val,x.property.symm⟩,
      fun _ => rfl, fun _ => rfl, fun _ => rfl⟩, ?_, ?_, fun p q => sq (row q) p,
      ?_, fun p _ x => (comm p _ x).symm⟩
    · intro p q x hx hy
      constructor
      · have hh : IsNormalisedCochain (row q) p x := by cases p <;> exact hx
        exact norm (row q) p x hh
      cases q with
      | zero => trivial
      | succ q =>
        intro i
        rw [comm, show M.smap _ x = _ from hy i]
        unfold hDiff
        simp only [M.cmap_zero]
        exact az _ _
    · intro p q x hx hy
      constructor
      · cases p with
        | zero => trivial
        | succ p =>
          intro i
          unfold vDiff
          rw [M.cmap_smap, show M.cmap (codegen p i) x = _ from hx i, M.smap_zero]
      cases q with
      | zero => trivial
      | succ q =>
        intro i
        unfold vDiff
        rw [← M.smap_comp, pair q ⟨0, by omega⟩ ⟨i.val+1, by omega⟩ (by simp), M.smap_comp]
        exact (congrArg (M.smap (coface q ⟨0, by omega⟩)) (hy i.succ)).trans (M.smap_zero _)
    · intro p q x hy
      unfold vDiff
      rw [← M.smap_comp, pair q ⟨0, by omega⟩ ⟨0, by omega⟩ (by simp), M.smap_comp]
      exact (congrArg (M.smap (coface q ⟨0, by omega⟩)) (hy 0)).trans (M.smap_zero _)
  · intro X A ι h t
    unfold cochainDiff
    simp only [← h, t.natural]
    rw [alt, Fin.sum_univ_two]
    exact add_neg_cancel (ι 1 (t.val 1))
  · clear sq norm tod ofN vanish pair dg az amap alt
    let X : CosimplicialSet :=
      ⟨fun n => Option (Fin (n+1)), fun α => Option.map α.fn,
       by intro n x; cases x <;> rfl, by intro l m n γ α x; cases x <;> rfl⟩
    let F (S : Type) : AbGroup :=
      ⟨FreeAbelianGroup S, 0, (· + ·), Neg.neg, add_assoc, add_comm, zero_add, neg_add_cancel⟩
    let Z : CosimplicialAb :=
      { obj := fun n => F (X.obj n)
        map := fun α => FreeAbelianGroup.map (X.map α)
        map_zero := fun α => map_zero (FreeAbelianGroup.map (X.map α))
        map_add := fun α => map_add (FreeAbelianGroup.map (X.map α))
        map_id := by
          intro n x
          change FreeAbelianGroup.map (X.map _) x = x
          rw [show X.map (DeltaHom.id n) = id from funext (X.map_id n)]
          exact FreeAbelianGroup.map_id_apply x
        map_comp := by
          intro l m n γ α x
          exact DFunLike.congr_fun (FreeAbelianGroup.lift_ext
            (FreeAbelianGroup.map (X.map (DeltaHom.comp γ α)))
            ((FreeAbelianGroup.map (X.map γ)).comp (FreeAbelianGroup.map (X.map α)))
            (by intro y; simp [X.map_comp])) x }
    refine ⟨X,Z,fun _ => FreeAbelianGroup.of, ?_, ?_, ?_, ?_⟩
    · intro m n α x
      exact (FreeAbelianGroup.map_of_apply _).symm
    · intro n H f
      refine ⟨FreeAbelianGroup.lift f, map_add (FreeAbelianGroup.lift f), FreeAbelianGroup.lift_apply_of f, ?_⟩
      intro ψ ha hf x
      change FreeAbelianGroup (X.obj n) → H.Carrier at ψ
      let g : FreeAbelianGroup (X.obj n) →+ H.Carrier :=
        { toFun := ψ, map_add' := ha
          map_zero' := by
            have e : ψ 0 = ψ 0 + ψ 0 := by
              have h : ψ (0 + 0) = ψ 0 + ψ 0 := ha 0 0
              rwa [zero_add] at h
            exact add_left_cancel (show ψ 0 + ψ 0 = ψ 0 + 0 by rw [← e, add_zero]) }
      exact FreeAbelianGroup.lift_unique f g hf
    · refine ⟨⟨fun _ => none, fun _ => rfl⟩, ?_⟩
      rintro ⟨v,hv⟩
      have e : v 0 = none := by
        have a := (hv (coface 0 0)).trans (hv (coface 0 1)).symm
        change Option.map _ (v 0) = Option.map _ (v 0) at a
        cases hh : v 0 with
        | none => rfl
        | some i =>
          rw [hh] at a
          fin_cases i
          exact False.elim (by exact (by decide : (1 : Fin 2) ≠ 0) (Option.some.inj a))
      have ev : v = fun _ => none := by
        funext n
        rw [← hv (show DeltaHom 0 n from ⟨fun _ => 0, fun _ _ _ => le_rfl⟩), e]
        rfl
      subst v
      rfl
    · let u (i : Fin 2) : X.obj 1 := some i
      refine ⟨⟨FreeAbelianGroup.of (u 0) - FreeAbelianGroup.of (u 1), ?_⟩, ?_⟩
      · intro j
        change FreeAbelianGroup.map (X.map (codegen 0 j)) (_ - _) = 0
        rw [map_sub, FreeAbelianGroup.map_of_apply, FreeAbelianGroup.map_of_apply, sub_eq_zero]
        apply congrArg FreeAbelianGroup.of
        exact congrArg some (Subsingleton.elim (_ : Fin 1) _)
      · change FreeAbelianGroup.of (u 0) - FreeAbelianGroup.of (u 1) ≠ 0
        exact sub_ne_zero.mpr (fun h => absurd (Option.some.inj (FreeAbelianGroup.of_injective h))
          (by decide : (0 : Fin 2) ≠ 1))
