import OMAStatements.S_mo_361038
import Mathlib

/-!
Surjectivity and extensivity force singletons to be fixed, hence all finite unions.
Use eventual membership along even numbers for the filter and iterate preimages.
-/

open OMA.S_mo_361038 in
theorem OMA.solution : type_of% @OMA.S_mo_361038.main := by
  classical
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rintro _ E φ ⟨ext, hu, sur⟩
    have mono (X Y : E → Prop) (h : SubSet X Y) : SubSet (φ X) (φ Y) := by
      have e : unionSet X Y = Y := by
        funext a
        exact propext ⟨fun t => Or.elim t (h a) id, Or.inr⟩
      intro a ha
      have t : unionSet (φ X) (φ Y) a := Or.inl ha
      rwa [← hu, e] at t
    have fixed (F : E → Prop) (hf : IsFiniteSet F) : φ F = F := by
      obtain ⟨l, hl⟩ := hf
      induction l generalizing F with
      | nil =>
        obtain ⟨Y, hy⟩ := sur F
        have eq : F = Y := by
          funext a
          exact propext ⟨fun t => (List.not_mem_nil ((hl a).mp t)).elim, by
            rw [← hy]
            exact ext Y a⟩
        exact (congrArg φ eq).trans hy
      | cons x l ih =>
        let A := fun a : E => a = x
        let B := fun a : E => a ∈ l
        have eq : F = unionSet A B := funext fun a => propext ((hl a).trans List.mem_cons)
        have fa : φ A = A := by
          obtain ⟨Z, hz⟩ := sur A
          have sub : SubSet Z A := by rw [← hz]; exact ext Z
          have zx : Z x := by
            by_contra hn
            have t : SubSet Z (fun _ => False) := by
              intro a ha
              have e : a = x := sub a ha
              exact hn (e ▸ ha)
            obtain ⟨W, hw⟩ := sur (fun _ => False)
            have bad := mono Z W (fun a ha => (t a ha).elim) x (by rw [hz])
            rw [hw] at bad
            exact bad
          have e : A = Z := funext fun a => propext ⟨fun h => (show a = x from h).symm ▸ zx, sub a⟩
          exact (congrArg φ e).trans hz
        rw [eq, hu, fa, ih B (fun _ => Iff.rfl)]
    refine ⟨⟨ext, fixed _ ⟨[], by simp [emptySet]⟩, hu⟩, mono, fixed, ?_⟩
    rintro ⟨l, hl⟩ ⟨X, hx⟩
    apply hx
    exact fixed X ⟨l.filter X, by simp [hl]⟩
  · rintro _ E φ ⟨ext, hu, sur⟩ ⟨X, hx⟩
    obtain ⟨Y, hy⟩ := sur X
    constructor
    · intro h
      exact hx (by simpa only [hy] using h Y)
    · intro inj
      apply hx
      funext a
      refine propext ⟨fun ha => ?_, ext X a⟩
      let A := fun b : E => b = a
      obtain ⟨Z, hz⟩ := sur A
      have sub : SubSet Z A := by rw [← hz]; exact ext Z
      have za : Z a := by
        by_contra hn
        obtain ⟨W, hw⟩ := sur (fun _ => False)
        have eq : Z = W := by
          funext b
          apply propext
          constructor
          · intro h
            have e : b = a := sub b h
            exact (hn (e ▸ h)).elim
          · intro h
            have t := ext W b h
            rw [hw] at t
            exact t.elim
        have t : A a := rfl
        rw [← hz, eq, hw] at t
        exact t
      have eq : unionSet Z X = X := by
        apply inj
        rw [hu, hz]
        funext b
        exact propext ⟨fun h => Or.elim h (fun e => (show b = a from e).symm ▸ ha) id, Or.inr⟩
      have t : unionSet Z X a := Or.inl za
      rwa [eq] at t
  · intro _ _ _ _
    let F := fun X : Nat → Prop => ∃ k : Nat, ∀ n : Nat, k ≤ n → X (2*n)
    refine ⟨F, ⟨?_, ⟨0, fun _ _ => trivial⟩, ?_, ?_⟩, ?_, ?_⟩
    · rintro ⟨k, h⟩
      exact h k le_rfl
    · rintro X Y h ⟨k, hk⟩
      exact ⟨k, fun n hn => h _ (hk n hn)⟩
    · rintro X Y ⟨k, hk⟩ ⟨m, hm⟩
      exact ⟨max k m, fun n hn => ⟨hk n (le_of_max_le_left hn), hm n (le_of_max_le_right hn)⟩⟩
    · rintro X ⟨l, h⟩
      refine ⟨l.sum + 1, fun n hn => ?_⟩
      by_contra bad
      have t := List.single_le_sum (l := l) (fun (x : Nat) _ => Nat.zero_le x) _ ((h _).mp bad)
      omega
    · refine ⟨fun n => n % 2 = 0, ⟨0, fun n _ => by omega⟩, ?_⟩
      rintro ⟨l, hl⟩
      have t := List.single_le_sum (l := l) (fun (x : Nat) _ => Nat.zero_le x) _
        ((hl (2*l.sum+1)).mp (by omega))
      omega
  · rintro dc _ φ ⟨ext, hu, sur⟩ X hx
    have mono (X Y : Nat → Prop) (h : SubSet X Y) : SubSet (φ X) (φ Y) := by
      have e : unionSet X Y = Y := by
        funext a
        exact propext ⟨fun t => Or.elim t (h a) id, Or.inr⟩
      intro a ha
      have t : unionSet (φ X) (φ Y) a := Or.inl ha
      rwa [← hu, e] at t
    have fixed (F : Nat → Prop) (hf : IsFiniteSet F) : φ F = F := by
      obtain ⟨l, hl⟩ := hf
      induction l generalizing F with
      | nil =>
        obtain ⟨Y, hy⟩ := sur F
        have eq : F = Y := by
          funext a
          exact propext ⟨fun t => (List.not_mem_nil ((hl a).mp t)).elim, by
            rw [← hy]
            exact ext Y a⟩
        exact (congrArg φ eq).trans hy
      | cons x l ih =>
        let A := fun a : Nat => a = x
        let B := fun a : Nat => a ∈ l
        have eq : F = unionSet A B := funext fun a => propext ((hl a).trans List.mem_cons)
        have fa : φ A = A := by
          obtain ⟨Z, hz⟩ := sur A
          have sub : SubSet Z A := by rw [← hz]; exact ext Z
          have zx : Z x := by
            by_contra hn
            have t : SubSet Z (fun _ => False) := by
              intro a ha
              have e : a = x := sub a ha
              exact hn (e ▸ ha)
            obtain ⟨W, hw⟩ := sur (fun _ => False)
            have bad := mono Z W (fun a ha => (t a ha).elim) x (by rw [hz])
            rw [hw] at bad
            exact bad
          have e : A = Z := funext fun a => propext ⟨fun h => (show a = x from h).symm ▸ zx, sub a⟩
          exact (congrArg φ e).trans hz
        rw [eq, hu, fa, ih B (fun _ => Iff.rfl)]
    obtain ⟨s, hs, h⟩ := dc (Nat → Prop) (fun a b => φ b = a) sur X
    have ne (n : Nat) : φ (s n) ≠ s n := by
      induction n with
      | zero => rwa [hs]
      | succ n ih =>
        intro e
        have t : s n = s (n+1) := (h n).symm.trans e
        exact ih (by rw [t]; exact e)
    refine ⟨s, hs, h, fun n => ⟨?_, ?_⟩, fun n t => ne n (fixed _ t)⟩
    · exact (h n) ▸ ext (s (n+1))
    · intro e
      exact ne (n+1) ((h n).trans e.symm)
  · intro _
    refine ⟨fun X _ => ∃ n, X n, ⟨fun X a h => ⟨a, h⟩, ?_, ?_⟩, ?_, ?_⟩
    · funext n
      simp [emptySet]
    · intro X Y
      funext a
      simp [unionSet, exists_or]
    · refine ⟨fun n => n = 0, fun h => ?_⟩
      have t := congrFun h 1
      simp at t
    · intro X
      funext a
      simp
