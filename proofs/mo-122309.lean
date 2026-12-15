import OMAStatements.S_mo_122309
import Mathlib

/-!
Split off the section by left subtraction and cancel to get uniqueness.
For a nonempty bar, prepending the unit shifts each face by one.
Associativity gives the cyclic identities and the inverse formulas.
-/

open OMA.S_mo_122309 in
theorem OMA.solution : type_of% @OMA.S_mo_122309.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro R S a n z b m w η ε assoc unit inv sub mapA mapN sec
    refine ⟨fun x => by rw [sec], ?_⟩
    intro x
    constructor
    · refine ⟨ε x, a (n (η (ε x))) x, ?_, ?_⟩
      · rw [← assoc, (inv _).1, (unit _).2]
      · rw [mapA, mapN, sec, (sub _).1]
    · intro s t u v e hu hv
      have h := congrArg ε e
      rw [mapA, mapA, hu, hv, sec, sec, (sub _).2, (sub _).2] at h
      subst t
      refine ⟨rfl, ?_⟩
      have he := congrArg (a (n (η s))) e
      rwa [← assoc, ← assoc, (inv _).2, (unit _).2, (unit _).2] at he
  · intro R N mul one act h
    constructor
    · rintro ⟨x,l,y⟩
      simp [extraDeg, barFace, h]
    · rintro k ⟨x,l,y⟩ hl
      cases l with
      | nil => exact (hl rfl).elim
      | cons a t =>
        cases k with
        | zero => simp [extraDeg, barFace, listMulAt]
        | succ k =>
          by_cases hlt : k < t.length
          · simp [extraDeg, barFace, hlt, listMulAt]
          · cases hp : popLast (a :: t) with
            | none => simp [extraDeg, barFace, hlt, popLast, hp]
            | some p =>
              rcases p with ⟨u,v⟩
              simp [extraDeg, barFace, hlt, popLast, hp]
  · intro R m e ha he
    refine ⟨fun x => ⟨(he x).2, (he x).1⟩, ?_, ?_⟩
    · rintro ⟨a,b,c⟩
      exact ⟨(ha a b c).symm, ha c a b, (ha b c a).symm⟩
    · intro f x
      simp only [hhBound12, hhBound1, cycFace1_0, cycFace1_1, cycFace2_0,
        cycFace2_1, cycFace2_2, ha]
      omega
  · intro R m e ha he
    refine ⟨⟨(he e).1, (he e).1⟩, ?_, ?_⟩
    · rintro u a v b ⟨hu,ha'⟩ ⟨hv,hb⟩
      constructor
      · rw [ha, ← ha v, hv, (he _).1, hu]
      · rw [ha, ← ha a, ha', (he _).1, hb]
    · intro u a b h k
      calc
        a = m a e := (he _).2.symm
        _ = m a (m u b) := by rw [k.1]
        _ = b := by rw [← ha, h.2, (he _).1]
