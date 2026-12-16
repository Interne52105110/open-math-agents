import OMAStatements.S_mo_500033
import Mathlib

/-!
The matrix of the comparison has identity entries on the diagonal and zeros
elsewhere. Sum the injection-projection composites over finite subsets to
obtain its inverse. Check naturality on individual matrix entries.
-/

open OMA.S_mo_500033 in
theorem OMA.solution : type_of% @OMA.S_mo_500033.main := by
  have entry (D : PreaddCat) (K : FinCoprod D) (P : FinProd D) (l : List D.Obj)
      (i j : Fin l.length) :
      D.comp (D.comp (P.proj l j) (normMap D K P l)) (K.inj l i) = kronHom D l i j := by
    unfold normMap
    rw [P.proj_lift, K.desc_inj]
  have invert (D : PreaddCat) (K : FinCoprod D) (P : FinProd D) (l : List D.Obj) :
      ∃ v : D.Hom (P.prod l) (K.coprod l),
        D.comp (normMap D K P l) v = D.id (P.prod l) ∧
        D.comp v (normMap D K P l) = D.id (K.coprod l) := by
    let N := normMap D K P l
    have partialInv (s : Finset (Fin l.length)) :
        ∃ v : D.Hom (P.prod l) (K.coprod l), ∀ j : Fin l.length,
          D.comp (D.comp (P.proj l j) N) v =
            (if j ∈ s then P.proj l j else D.zero _ _) ∧
          D.comp v (D.comp N (K.inj l j)) =
            (if j ∈ s then K.inj l j else D.zero _ _) := by
      induction s using Finset.induction_on with
      | empty =>
        refine ⟨D.zero _ _, fun j => ?_⟩
        simp [D.comp_zero, D.zero_comp]
      | @insert i s hi ih =>
        obtain ⟨v, hv⟩ := ih
        refine ⟨D.add (D.comp (K.inj l i) (P.proj l i)) v, fun j => ?_⟩
        rw [D.comp_add, D.add_comp, (hv j).1, (hv j).2, D.comp_assoc,
          ← D.comp_assoc (K.inj l i), D.comp_assoc (P.proj l i) N]
        unfold N
        rw [entry, entry]
        by_cases e : i = j
        · subst j
          have az {X Y : D.Obj} (f : D.Hom X Y) : D.add f (D.zero _ _) = f :=
            (D.add_comm _ _).trans (D.zero_add f)
          simp [kronHom, hi, D.id_comp, D.comp_id, az]
        · simp [kronHom, e, Ne.symm e, D.zero_comp, D.comp_zero, D.zero_add]
    obtain ⟨v, hv⟩ := partialInv Finset.univ
    refine ⟨v, P.lift_uniq _ _ _ _ (fun j => ?_), K.desc_uniq _ _ _ _ (fun j => ?_)⟩
    · rw [D.comp_assoc, D.comp_id]
      simpa using (hv j).1
    · rw [← D.comp_assoc, D.id_comp]
      simpa using (hv j).2
  have natural (D : PreaddCat) (K : FinCoprod D) (P : FinProd D)
      (a b : List D.Obj) (h : a.length = b.length)
      (f : ∀ i : Fin a.length, D.Hom (a.get i) (b.get ⟨i.val, h ▸ i.isLt⟩)) :
      D.comp (prodMap D P a b h f) (normMap D K P a) =
        D.comp (normMap D K P b) (coprodMap D K a b h f) := by
    apply P.lift_uniq
    intro j
    apply K.desc_uniq
    intro i
    unfold prodMap coprodMap
    rw [D.comp_assoc, P.proj_lift, D.comp_assoc (P.proj b j),
      ← D.comp_assoc (D.comp (P.proj b j) _), K.desc_inj,
      D.comp_assoc (D.comp (P.proj b j) _), entry,
      ← D.comp_assoc _ (normMap D K P a), ← D.comp_assoc, D.comp_assoc (P.proj a _), entry]
    by_cases e : i.val = j.val
    · have he : j = ⟨i.val, h ▸ i.isLt⟩ := Fin.ext e.symm
      subst j
      simp [kronHom, D.comp_id, D.id_comp]
    · have e₁ : i ≠ (⟨j.val, h.symm ▸ j.isLt⟩ : Fin a.length) := fun q => e (congrArg Fin.val q)
      have e₂ : (⟨i.val, h ▸ i.isLt⟩ : Fin b.length) ≠ j := fun q => e (congrArg Fin.val q)
      simp [kronHom, e₁, e₂, D.comp_zero, D.zero_comp]
  refine ⟨⟨?_, ?_, ?_⟩, invert, ⟨?_, ?_, ?_, ?_⟩, ?_⟩
  · intro M m D K F G H c
    let l := dayFibObjs m D F G c
    refine ⟨fun u i => D.comp u (K.inj l i), K.desc l (H c), fun u => ?_, fun f => ?_⟩
    · exact K.desc_uniq l _ _ _ (K.desc_inj l _ _)
    · exact funext (K.desc_inj l _ f)
  · intro M m D P F G H c
    let l := dayFibObjs m D F G c
    refine ⟨fun u i => D.comp (P.proj l i) u, P.lift l (H c), fun u => ?_, fun f => ?_⟩
    · exact P.lift_uniq l _ _ _ (P.proj_lift l _ _)
    · exact funext (P.proj_lift l _ f)
  · intro D P
    exact ⟨⟨P.prod, P.proj, P.lift, P.proj_lift, P.lift_uniq⟩, rfl⟩
  · intro M m D K P F1 F2 G1 G2 α β c
    unfold dayRanMap dayLanMap normDay
    apply natural
  · intro D K P l
    unfold braidRanMap braidLanMap
    apply natural
  · intro M m D K P c
    exact invert _ K P _
  · intro D K P l
    unfold assocRanMap assocLanMap
    apply natural
  · refine ⟨⟨inferInstance, 0, Nat.add, Nat.add_assoc, Nat.add_comm, Nat.zero_add,
        natAddFib, ?_, ?_⟩, rfl, rfl, rfl⟩
    · intro c
      exact List.Nodup.map (fun _ _ h => congrArg Prod.fst h) List.nodup_range
    · rintro c ⟨x, y⟩
      simp [natAddFib]
      omega
