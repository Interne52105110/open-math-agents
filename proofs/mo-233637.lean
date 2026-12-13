import OMAStatements.S_mo_233637
import Mathlib

/-!
Transport vanishing across isomorphisms and characterize it by annihilation by one.
In the exact sequence lift a kernel element to the preceding vanishing group.
-/

open OMA.S_mo_233637 in
theorem OMA.solution : type_of% @OMA.S_mo_233637.main := by
  have hz {A B : Type} [AddCommGroup A] [AddCommGroup B] {f : A → B}
      (h : IsAddHom f) : f 0 = 0 := by
    have e := h 0 0
    rw [zero_add] at e
    exact (add_left_cancel (show f 0 + f 0 = f 0 + 0 by rw [← e, add_zero]))
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro H _
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro t d ht hd
      exact le_of_not_gt fun h => ht.2 (hd.1 t h)
    · intro t u ht hu
      exact le_antisymm (le_of_not_gt fun h => hu.2 (ht.1 u h))
        (le_of_not_gt fun h => ht.2 (hu.1 t h))
    · intro t u ht hu
      exact le_antisymm (le_of_not_gt fun h => ht.2 (hu.1 t h))
        (le_of_not_gt fun h => hu.2 (ht.1 u h))
    · intro t d ht hd
      constructor
      · rintro rfl i hi
        exact (lt_or_gt_of_ne hi).elim (ht.1 i) (hd.1 i)
      · exact fun h => Classical.byContradiction fun e => ht.2 (h t e)
  · intro H K _ _ h
    have eq (i : ℕ) : IsSubsingletonGroup (H i) ↔ IsSubsingletonGroup (K i) := by
      obtain ⟨f, ha, hi, hs⟩ := h i
      constructor
      · intro a y
        obtain ⟨x,rfl⟩ := hs y
        rw [a x, hz ha]
      · intro b x
        exact hi _ _ ((b _).trans (b _).symm)
    simp [HasDepth, HasDim, eq]
  · intro R _ H _ s h
    have ideal (i : ℕ) : IsIdeal (Annihilator (s i)) := by
      obtain ⟨_,hm,ha,hb⟩ := h i
      refine ⟨fun x => hz (f := fun r => s i r x) (fun a b => ha a b x), ?_, ?_⟩
      · intro a b u v x
        rw [ha, u x, v x, zero_add]
      · intro a b v x
        rw [hm, v x]
        exact hz (hb a)
    have one (i : ℕ) : IsSubsingletonGroup (H i) ↔ Annihilator (s i) 1 :=
      ⟨fun a x => a _, fun b x => ((h i).1 x).symm.trans (b x)⟩
    refine ⟨ideal, ?_, one, fun i => ⟨fun a r x => a _, fun b => (one i).mpr (b 1)⟩, ?_, ?_⟩
    · exact fun _ => ⟨fun i _ => (ideal i).1,
        fun a b u v i hi => (ideal i).2.1 a b (u i hi) (v i hi),
        fun a b v i hi => (ideal i).2.2 a b (v i hi)⟩
    · intro t d ht hd
      constructor
      · rintro rfl i hi
        exact (one i).mp (ht.1 i hi)
      · intro u
        exact le_antisymm (le_of_not_gt fun e => ht.2 (hd.1 t e))
          (le_of_not_gt fun e => ht.2 ((one t).mpr (u t e)))
    · intro t d m p ht _ hm ha hp hn hu
      have inc : ∀ r, m r → p r := fun r hr => hu r (fun i hi => ha i hi r hr)
      exact ⟨lt_of_not_ge fun e => hn (hu 1 fun i hi => (one i).mp (ht.1 i (hi.trans_le e))),
        fun r => ⟨(hm p hp inc).resolve_right hn r, inc r⟩⟩
  · rintro A B C _ _ _ a b d ⟨ha, _, hd, hi, hab, _, hda⟩
    have mid (i : ℕ) (u : IsSubsingletonGroup (A i)) (v : IsSubsingletonGroup (C i)) :
        IsSubsingletonGroup (B i) := by
      intro x
      obtain ⟨y,rfl⟩ := (hab i x).mp (v _)
      rw [u y, hz (ha i)]
    refine ⟨fun _ u v i e => mid i (u i e) (v i e), ?_,
      fun _ u v i e => mid i (u i e) (v i e)⟩
    intro t u v i e x
    cases i with
    | zero => exact hi _ _ ((u 0 e _).trans (u 0 e _).symm)
    | succ i =>
      obtain ⟨y,rfl⟩ := (hda i x).mp (u _ e _)
      rw [v i e y, hz (hd i)]
