import OMAStatements.S_mo_351067
import Mathlib

/-!
Induct on the move sequences for the numerical bounds.
Reduction produces a word whose every suffix is stable at its head.
Join the two reduction paths at their common endpoint.
-/

open OMA.S_mo_351067 in
theorem OMA.solution : type_of% @OMA.S_mo_351067.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro ms d e h
    induction h with
    | nil => simp [countR1]
    | cons s _ ih =>
      cases s <;> simp only [DiagState.writhe, DiagState.crossings, countR1, countR2] at ih ⊢ <;> omega
  · intro ms d e h
    induction h with
    | nil => simp
    | cons s _ ih =>
      cases s <;> simp only [LinkState.twiceLk, LinkState.mixed, countLinkR2] at ih ⊢ <;> omega
  · let pushL (i : Nat) (b : Bool) (w : BraidWord) : BraidWord :=
      match w with
      | [] => [(i,b)]
      | (j,c)::t => if i = j ∧ b = !c then t else (i,b)::(j,c)::t
    have red (i b w) : freeRed ((i,b)::w) = pushL i b (freeRed w) := by
      rw [freeRed]
      cases freeRed w with
      | nil => rfl
      | cons a t => cases a; rfl
    let Good (w : BraidWord) := ∀ (u : BraidWord) i b t, w = u ++ (i,b)::t →
      pushL i b t = (i,b)::t
    have gc (a : BraidLetter) (w : BraidWord) (h : Good w)
        (e : pushL a.1 a.2 w = a::w) : Good (a::w) := by
      intro u i b t eq
      cases u with
      | nil =>
        obtain ⟨rfl, rfl⟩ := List.cons.inj eq
        exact e
      | cons x u => exact h u i b t (List.cons.inj eq).2
    have good (w : BraidWord) : Good (freeRed w) := by
      induction w with
      | nil =>
        intro u i b t h
        have := congrArg List.length h
        simp [freeRed] at this
      | cons a w ih =>
        obtain ⟨i,b⟩ := a
        rw [red]
        cases hw : freeRed w with
        | nil =>
          rw [hw] at ih
          exact gc (i,b) [] ih rfl
        | cons a t =>
          obtain ⟨j,c⟩ := a
          rw [hw] at ih
          by_cases h : i = j ∧ b = !c
          · simp only [pushL, if_pos h]
            exact fun u k d v eq => ih ((j,c)::u) k d v (congrArg (List.cons (j,c)) eq)
          · have e : pushL i b ((j,c)::t) = (i,b)::(j,c)::t := if_neg h
            rw [e]
            exact gc (i,b) _ ih e
    have cancel (u v : BraidWord) (i : Nat) (b : Bool) :
        freeRed (u ++ (i,b)::(i,!b)::v) = freeRed (u ++ v) := by
      induction u with
      | cons a u ih =>
        obtain ⟨j,c⟩ := a
        rw [List.cons_append, List.cons_append, red, red, ih]
      | nil =>
        rw [List.nil_append, List.nil_append, red, red]
        cases hv : freeRed v with
        | nil => simp [pushL]
        | cons a t =>
          obtain ⟨j,c⟩ := a
          by_cases h : i = j ∧ (!b) = !c
          · rw [show pushL i (!b) ((j,c)::t) = t from if_pos h]
            obtain ⟨rfl, hc⟩ := h
            have : b = c := by simpa using hc
            subst c
            exact good v [] i b t hv
          · rw [show pushL i (!b) ((j,c)::t) = (i,!b)::(j,c)::t from if_neg h]
            simp [pushL]
    have join {k l : Nat} {x y z : BraidWord} (p : R2Path k x y) (q : R2Path l y z) :
        R2Path (l+k) x z := by
      induction p with
      | nil => exact q
      | cons s _ ih => exact .cons s (ih q)
    have rev {k : Nat} {x y : BraidWord} (p : R2Path k x y) : R2Path k y x := by
      induction p with
      | nil => exact .nil _
      | @cons k x y z s _ ih =>
        have r : R2Step y x := by
          cases s with
          | add => exact .del _ _ _ _
          | del => exact .add _ _ _ _
        rw [Nat.add_comm k 1]
        exact join ih (.cons r (.nil _))
    have liftP (a : BraidLetter) {k : Nat} {x y : BraidWord} (p : R2Path k x y) :
        R2Path k (a::x) (a::y) := by
      induction p with
      | nil => exact .nil _
      | cons s _ ih =>
        refine .cons ?_ ih
        cases s with
        | add u v i b => exact .add (a::u) v i b
        | del u v i b => exact .del (a::u) v i b
    have path (w : BraidWord) : ∃ k, R2Path k w (freeRed w) ∧
        2*k + (freeRed w).length = w.length := by
      induction w with
      | nil => exact ⟨0, .nil _, rfl⟩
      | cons a w ih =>
        obtain ⟨i,b⟩ := a
        obtain ⟨k,p,h⟩ := ih
        have q := liftP (i,b) p
        rw [red]
        cases hw : freeRed w with
        | nil =>
          rw [hw] at q h
          exact ⟨k, q, by simp only [pushL, List.length_cons, List.length_nil] at *; omega⟩
        | cons a t =>
          obtain ⟨j,c⟩ := a
          rw [hw] at q h
          simp only [List.length_cons] at h ⊢
          by_cases e : i = j ∧ b = !c
          · rw [show pushL i b ((j,c)::t) = t from if_pos e]
            obtain ⟨rfl,rfl⟩ := e
            have s : R2Step ((i,!c)::(i,c)::t) t := by
              simpa using R2Step.del [] t i (!c)
            exact ⟨1+k, join q (.cons s (.nil _)), by omega⟩
          · rw [show pushL i b ((j,c)::t) = (i,b)::(j,c)::t from if_neg e]
            exact ⟨k, q, by simp only [List.length_cons]; omega⟩
    intro x y
    constructor
    · intro e
      obtain ⟨k,p,h⟩ := path x
      obtain ⟨l,q,g⟩ := path y
      rw [← e] at q g
      exact ⟨l+k, join p (rev q), by omega⟩
    · intro k p
      induction p with
      | nil => simp
      | cons s _ ih =>
        cases s with
        | add u v i b =>
          rw [cancel] at ih
          simp only [List.length_append, List.length_cons] at ih ⊢
          exact ⟨ih.1, by omega⟩
        | del u v i b =>
          rw [cancel]
          simp only [List.length_append, List.length_cons] at ih ⊢
          exact ⟨ih.1, by omega⟩
  · have app (u v : BraidWord) : braidWrithe (u ++ v) = braidWrithe u + braidWrithe v := by
      induction u with
      | nil => simp [braidWrithe]
      | cons a u ih =>
        obtain ⟨i,b⟩ := a
        cases b <;> simp [braidWrithe, ih] <;> omega
    have pos (u v : BraidWord) : IsPositive (u ++ v) ↔ IsPositive u ∧ IsPositive v := by
      simp only [IsPositive, List.mem_append]
      grind
    have pc (a : BraidLetter) (u : BraidWord) : IsPositive (a::u) ↔ a.2 = true ∧ IsPositive u := by
      simp [IsPositive]
    intro x y p
    induction p with
    | nil => simp
    | @cons x y z s _ ih =>
      have h : x.length = y.length ∧ braidWrithe x = braidWrithe y ∧
          (IsPositive x ↔ IsPositive y) := by
        cases s with
        | braid u v i b => cases b <;> simp [app, pos, pc, braidWrithe]
        | comm u v i j b c _ =>
          cases b <;> cases c <;> simp [app, pos, pc, braidWrithe]
      exact ⟨h.1.trans ih.1, h.2.1.trans ih.2.1, h.2.2.trans ih.2.2⟩
