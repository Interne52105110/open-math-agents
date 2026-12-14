import OMAStatements.S_mo_218560
import Mathlib

/-!
Check the two explicit finite tables by kernel reduction.
Sixteen instances of the two sign restrictions suffice to force
a Boolean contradiction.
-/

open OMA.S_mo_218560 in
theorem OMA.solution : type_of% @OMA.S_mo_218560.main := by
  refine ⟨by decide +kernel, by decide +kernel, ?_⟩
  rintro ⟨s, h₁, h₂⟩
  have c0 : noABA (s 0 1 7 8) (s 0 3 7 8) (s 0 6 7 8) :=
    h₁ 0 7 8 1 3 6 (by decide)
  have c1 : noABA (s 0 1 3 8) (s 1 2 3 8) (s 1 3 7 8) :=
    h₁ 1 3 8 0 2 7 (by decide)
  have c2 : noABA (s 1 3 5 8) (s 2 3 5 8) (s 3 4 5 8) :=
    h₁ 3 5 8 1 2 4 (by decide)
  have c3 : noABA (s 1 3 5 8) (s 3 4 5 8) (s 3 5 7 8) :=
    h₁ 3 5 8 1 4 7 (by decide)
  have c4 : noABA (s 0 3 7 8) (s 1 3 7 8) (s 3 5 7 8) :=
    h₁ 3 7 8 0 1 5 (by decide)
  have c5 : noABA (s 0 3 7 8) (s 3 5 7 8) (s 3 6 7 8) :=
    h₁ 3 7 8 0 5 6 (by decide)
  have c6 : noABA (s 1 3 7 8) (s 2 3 7 8) (s 3 5 7 8) :=
    h₁ 3 7 8 1 2 5 (by decide)
  have c7 : noABA (s 0 5 7 8) (s 3 5 7 8) (s 5 6 7 8) :=
    h₁ 5 7 8 0 3 6 (by decide)
  have c8 : noABA (s 1 5 7 8) (s 3 5 7 8) (s 4 5 7 8) :=
    h₁ 5 7 8 1 3 4 (by decide)
  have c9 : noABA (s 1 5 7 8) (s 4 5 7 8) (s 5 6 7 8) :=
    h₁ 5 7 8 1 4 6 (by decide)
  have c10 : noABA (s 0 3 7 8) (!s 0 1 7 8) (!s 0 1 3 8) :=
    h₂ 0 8 1 3 7 (by decide)
  have c11 : noABA (!s 2 3 5 8) (s 1 3 5 8) (!s 1 2 3 8) :=
    h₂ 3 8 1 2 5 (by decide)
  have c12 : noABA (!s 2 3 7 8) (s 1 3 7 8) (!s 1 2 3 8) :=
    h₂ 3 8 1 2 7 (by decide)
  have c13 : noABA (!s 4 5 7 8) (s 3 5 7 8) (!s 3 4 5 8) :=
    h₂ 5 8 3 4 7 (by decide)
  have c14 : noABA (!s 3 6 7 8) (!s 0 6 7 8) (s 0 3 7 8) :=
    h₂ 7 8 0 3 6 (by decide)
  have c15 : noABA (!s 5 6 7 8) (!s 0 6 7 8) (s 0 5 7 8) :=
    h₂ 7 8 0 5 6 (by decide)
  clear h₁ h₂
  cases e120 : s 3 5 7 8 with
  | false =>
    cases e46 : s 0 3 7 8 with
    | false =>
      have e81 : s 1 3 7 8 = false := by
        have h := c4
        rw [e46, e120] at h
        exact (show ∀ u : Bool, noABA false u false → u = false by
          intro u; unfold noABA; cases u <;> decide) _ h
      have e101 : s 2 3 7 8 = false := by
        have h := c6
        rw [e81, e120] at h
        exact (show ∀ u : Bool, noABA false u false → u = false by
          intro u; unfold noABA; cases u <;> decide) _ h
      have e61 : s 1 2 3 8 = true := by
        have h := c12
        rw [e101, e81] at h
        exact (show ∀ u : Bool, noABA true false (!u) → u = true by
          intro u; unfold noABA; cases u <;> decide) _ h
      have e11 : s 0 1 3 8 = true := by
        have h := c1
        rw [e61, e81] at h
        exact (show ∀ u : Bool, noABA u true false → u = true by
          intro u; unfold noABA; cases u <;> decide) _ h
      have e21 : s 0 1 7 8 = true := by
        have h := c10
        rw [e46, e11] at h
        exact (show ∀ u : Bool, noABA false (!u) false → u = true by
          intro u; unfold noABA; cases u <;> decide) _ h
      have e56 : s 0 6 7 8 = false := by
        have h := c0
        rw [e21, e46] at h
        exact (show ∀ u : Bool, noABA true false u → u = false by
          intro u; unfold noABA; cases u <;> decide) _ h
      have e121 : s 3 6 7 8 = false := by
        have h := c14
        rw [e56, e46] at h
        exact (show ∀ u : Bool, noABA (!u) true false → u = false by
          intro u; unfold noABA; cases u <;> decide) _ h
      cases e78 : s 1 3 5 8 with
      | false =>
        have e114 : s 3 4 5 8 = false := by
          have h := c3
          rw [e78, e120] at h
          exact (show ∀ u : Bool, noABA false u false → u = false by
            intro u; unfold noABA; cases u <;> decide) _ h
        have e98 : s 2 3 5 8 = false := by
          have h := c2
          rw [e78, e114] at h
          exact (show ∀ u : Bool, noABA false u false → u = false by
            intro u; unfold noABA; cases u <;> decide) _ h
        have e124 : s 4 5 7 8 = true := by
          have h := c13
          rw [e120, e114] at h
          exact (show ∀ u : Bool, noABA (!u) false true → u = true by
            intro u; unfold noABA; cases u <;> decide) _ h
        have e90 : s 1 5 7 8 = false := by
          have h := c8
          rw [e120, e124] at h
          exact (show ∀ u : Bool, noABA u false true → u = false by
            intro u; unfold noABA; cases u <;> decide) _ h
        have e126 : s 5 6 7 8 = true := by
          have h := c9
          rw [e90, e124] at h
          exact (show ∀ u : Bool, noABA false true u → u = true by
            intro u; unfold noABA; cases u <;> decide) _ h
        have e55 : s 0 5 7 8 = false := by
          have h := c7
          rw [e120, e126] at h
          exact (show ∀ u : Bool, noABA u false true → u = false by
            intro u; unfold noABA; cases u <;> decide) _ h
        have h := c15
        rw [e126, e56, e55] at h
        exact (show ¬ noABA false true false by unfold noABA; decide) h
      | true =>
        have e98 : s 2 3 5 8 = false := by
          have h := c11
          rw [e78, e61] at h
          exact (show ∀ u : Bool, noABA (!u) true false → u = false by
            intro u; unfold noABA; cases u <;> decide) _ h
        have e114 : s 3 4 5 8 = false := by
          have h := c2
          rw [e78, e98] at h
          exact (show ∀ u : Bool, noABA true false u → u = false by
            intro u; unfold noABA; cases u <;> decide) _ h
        have e124 : s 4 5 7 8 = true := by
          have h := c13
          rw [e120, e114] at h
          exact (show ∀ u : Bool, noABA (!u) false true → u = true by
            intro u; unfold noABA; cases u <;> decide) _ h
        have e90 : s 1 5 7 8 = false := by
          have h := c8
          rw [e120, e124] at h
          exact (show ∀ u : Bool, noABA u false true → u = false by
            intro u; unfold noABA; cases u <;> decide) _ h
        have e126 : s 5 6 7 8 = true := by
          have h := c9
          rw [e90, e124] at h
          exact (show ∀ u : Bool, noABA false true u → u = true by
            intro u; unfold noABA; cases u <;> decide) _ h
        have e55 : s 0 5 7 8 = false := by
          have h := c7
          rw [e120, e126] at h
          exact (show ∀ u : Bool, noABA u false true → u = false by
            intro u; unfold noABA; cases u <;> decide) _ h
        have h := c15
        rw [e126, e56, e55] at h
        exact (show ¬ noABA false true false by unfold noABA; decide) h
    | true =>
      have e121 : s 3 6 7 8 = false := by
        have h := c5
        rw [e46, e120] at h
        exact (show ∀ u : Bool, noABA true false u → u = false by
          intro u; unfold noABA; cases u <;> decide) _ h
      have e56 : s 0 6 7 8 = false := by
        have h := c14
        rw [e121, e46] at h
        exact (show ∀ u : Bool, noABA true (!u) true → u = false by
          intro u; unfold noABA; cases u <;> decide) _ h
      have e21 : s 0 1 7 8 = true := by
        have h := c0
        rw [e46, e56] at h
        exact (show ∀ u : Bool, noABA u true false → u = true by
          intro u; unfold noABA; cases u <;> decide) _ h
      have e11 : s 0 1 3 8 = true := by
        have h := c10
        rw [e46, e21] at h
        exact (show ∀ u : Bool, noABA true false (!u) → u = true by
          intro u; unfold noABA; cases u <;> decide) _ h
      cases e81 : s 1 3 7 8 with
      | false =>
        have e101 : s 2 3 7 8 = false := by
          have h := c6
          rw [e81, e120] at h
          exact (show ∀ u : Bool, noABA false u false → u = false by
            intro u; unfold noABA; cases u <;> decide) _ h
        have e61 : s 1 2 3 8 = true := by
          have h := c12
          rw [e101, e81] at h
          exact (show ∀ u : Bool, noABA true false (!u) → u = true by
            intro u; unfold noABA; cases u <;> decide) _ h
        cases e78 : s 1 3 5 8 with
        | false =>
          have e114 : s 3 4 5 8 = false := by
            have h := c3
            rw [e78, e120] at h
            exact (show ∀ u : Bool, noABA false u false → u = false by
              intro u; unfold noABA; cases u <;> decide) _ h
          have e98 : s 2 3 5 8 = false := by
            have h := c2
            rw [e78, e114] at h
            exact (show ∀ u : Bool, noABA false u false → u = false by
              intro u; unfold noABA; cases u <;> decide) _ h
          have e124 : s 4 5 7 8 = true := by
            have h := c13
            rw [e120, e114] at h
            exact (show ∀ u : Bool, noABA (!u) false true → u = true by
              intro u; unfold noABA; cases u <;> decide) _ h
          have e90 : s 1 5 7 8 = false := by
            have h := c8
            rw [e120, e124] at h
            exact (show ∀ u : Bool, noABA u false true → u = false by
              intro u; unfold noABA; cases u <;> decide) _ h
          have e126 : s 5 6 7 8 = true := by
            have h := c9
            rw [e90, e124] at h
            exact (show ∀ u : Bool, noABA false true u → u = true by
              intro u; unfold noABA; cases u <;> decide) _ h
          have e55 : s 0 5 7 8 = false := by
            have h := c7
            rw [e120, e126] at h
            exact (show ∀ u : Bool, noABA u false true → u = false by
              intro u; unfold noABA; cases u <;> decide) _ h
          have h := c15
          rw [e126, e56, e55] at h
          exact (show ¬ noABA false true false by unfold noABA; decide) h
        | true =>
          have e98 : s 2 3 5 8 = false := by
            have h := c11
            rw [e78, e61] at h
            exact (show ∀ u : Bool, noABA (!u) true false → u = false by
              intro u; unfold noABA; cases u <;> decide) _ h
          have e114 : s 3 4 5 8 = false := by
            have h := c2
            rw [e78, e98] at h
            exact (show ∀ u : Bool, noABA true false u → u = false by
              intro u; unfold noABA; cases u <;> decide) _ h
          have e124 : s 4 5 7 8 = true := by
            have h := c13
            rw [e120, e114] at h
            exact (show ∀ u : Bool, noABA (!u) false true → u = true by
              intro u; unfold noABA; cases u <;> decide) _ h
          have e90 : s 1 5 7 8 = false := by
            have h := c8
            rw [e120, e124] at h
            exact (show ∀ u : Bool, noABA u false true → u = false by
              intro u; unfold noABA; cases u <;> decide) _ h
          have e126 : s 5 6 7 8 = true := by
            have h := c9
            rw [e90, e124] at h
            exact (show ∀ u : Bool, noABA false true u → u = true by
              intro u; unfold noABA; cases u <;> decide) _ h
          have e55 : s 0 5 7 8 = false := by
            have h := c7
            rw [e120, e126] at h
            exact (show ∀ u : Bool, noABA u false true → u = false by
              intro u; unfold noABA; cases u <;> decide) _ h
          have h := c15
          rw [e126, e56, e55] at h
          exact (show ¬ noABA false true false by unfold noABA; decide) h
      | true =>
        have e61 : s 1 2 3 8 = true := by
          have h := c1
          rw [e11, e81] at h
          exact (show ∀ u : Bool, noABA true u true → u = true by
            intro u; unfold noABA; cases u <;> decide) _ h
        have e101 : s 2 3 7 8 = false := by
          have h := c12
          rw [e81, e61] at h
          exact (show ∀ u : Bool, noABA (!u) true false → u = false by
            intro u; unfold noABA; cases u <;> decide) _ h
        cases e78 : s 1 3 5 8 with
        | false =>
          have e114 : s 3 4 5 8 = false := by
            have h := c3
            rw [e78, e120] at h
            exact (show ∀ u : Bool, noABA false u false → u = false by
              intro u; unfold noABA; cases u <;> decide) _ h
          have e98 : s 2 3 5 8 = false := by
            have h := c2
            rw [e78, e114] at h
            exact (show ∀ u : Bool, noABA false u false → u = false by
              intro u; unfold noABA; cases u <;> decide) _ h
          have e124 : s 4 5 7 8 = true := by
            have h := c13
            rw [e120, e114] at h
            exact (show ∀ u : Bool, noABA (!u) false true → u = true by
              intro u; unfold noABA; cases u <;> decide) _ h
          have e90 : s 1 5 7 8 = false := by
            have h := c8
            rw [e120, e124] at h
            exact (show ∀ u : Bool, noABA u false true → u = false by
              intro u; unfold noABA; cases u <;> decide) _ h
          have e126 : s 5 6 7 8 = true := by
            have h := c9
            rw [e90, e124] at h
            exact (show ∀ u : Bool, noABA false true u → u = true by
              intro u; unfold noABA; cases u <;> decide) _ h
          have e55 : s 0 5 7 8 = false := by
            have h := c7
            rw [e120, e126] at h
            exact (show ∀ u : Bool, noABA u false true → u = false by
              intro u; unfold noABA; cases u <;> decide) _ h
          have h := c15
          rw [e126, e56, e55] at h
          exact (show ¬ noABA false true false by unfold noABA; decide) h
        | true =>
          have e98 : s 2 3 5 8 = false := by
            have h := c11
            rw [e78, e61] at h
            exact (show ∀ u : Bool, noABA (!u) true false → u = false by
              intro u; unfold noABA; cases u <;> decide) _ h
          have e114 : s 3 4 5 8 = false := by
            have h := c2
            rw [e78, e98] at h
            exact (show ∀ u : Bool, noABA true false u → u = false by
              intro u; unfold noABA; cases u <;> decide) _ h
          have e124 : s 4 5 7 8 = true := by
            have h := c13
            rw [e120, e114] at h
            exact (show ∀ u : Bool, noABA (!u) false true → u = true by
              intro u; unfold noABA; cases u <;> decide) _ h
          have e90 : s 1 5 7 8 = false := by
            have h := c8
            rw [e120, e124] at h
            exact (show ∀ u : Bool, noABA u false true → u = false by
              intro u; unfold noABA; cases u <;> decide) _ h
          have e126 : s 5 6 7 8 = true := by
            have h := c9
            rw [e90, e124] at h
            exact (show ∀ u : Bool, noABA false true u → u = true by
              intro u; unfold noABA; cases u <;> decide) _ h
          have e55 : s 0 5 7 8 = false := by
            have h := c7
            rw [e120, e126] at h
            exact (show ∀ u : Bool, noABA u false true → u = false by
              intro u; unfold noABA; cases u <;> decide) _ h
          have h := c15
          rw [e126, e56, e55] at h
          exact (show ¬ noABA false true false by unfold noABA; decide) h
  | true =>
    cases e46 : s 0 3 7 8 with
    | false =>
      have e121 : s 3 6 7 8 = true := by
        have h := c5
        rw [e46, e120] at h
        exact (show ∀ u : Bool, noABA false true u → u = true by
          intro u; unfold noABA; cases u <;> decide) _ h
      have e56 : s 0 6 7 8 = true := by
        have h := c14
        rw [e121, e46] at h
        exact (show ∀ u : Bool, noABA false (!u) false → u = true by
          intro u; unfold noABA; cases u <;> decide) _ h
      have e21 : s 0 1 7 8 = false := by
        have h := c0
        rw [e46, e56] at h
        exact (show ∀ u : Bool, noABA u false true → u = false by
          intro u; unfold noABA; cases u <;> decide) _ h
      have e11 : s 0 1 3 8 = false := by
        have h := c10
        rw [e46, e21] at h
        exact (show ∀ u : Bool, noABA false true (!u) → u = false by
          intro u; unfold noABA; cases u <;> decide) _ h
      cases e81 : s 1 3 7 8 with
      | false =>
        have e61 : s 1 2 3 8 = false := by
          have h := c1
          rw [e11, e81] at h
          exact (show ∀ u : Bool, noABA false u false → u = false by
            intro u; unfold noABA; cases u <;> decide) _ h
        have e101 : s 2 3 7 8 = true := by
          have h := c12
          rw [e81, e61] at h
          exact (show ∀ u : Bool, noABA (!u) false true → u = true by
            intro u; unfold noABA; cases u <;> decide) _ h
        cases e78 : s 1 3 5 8 with
        | false =>
          have e98 : s 2 3 5 8 = true := by
            have h := c11
            rw [e78, e61] at h
            exact (show ∀ u : Bool, noABA (!u) false true → u = true by
              intro u; unfold noABA; cases u <;> decide) _ h
          have e114 : s 3 4 5 8 = true := by
            have h := c2
            rw [e78, e98] at h
            exact (show ∀ u : Bool, noABA false true u → u = true by
              intro u; unfold noABA; cases u <;> decide) _ h
          have e124 : s 4 5 7 8 = false := by
            have h := c13
            rw [e120, e114] at h
            exact (show ∀ u : Bool, noABA (!u) true false → u = false by
              intro u; unfold noABA; cases u <;> decide) _ h
          have e90 : s 1 5 7 8 = true := by
            have h := c8
            rw [e120, e124] at h
            exact (show ∀ u : Bool, noABA u true false → u = true by
              intro u; unfold noABA; cases u <;> decide) _ h
          have e126 : s 5 6 7 8 = false := by
            have h := c9
            rw [e90, e124] at h
            exact (show ∀ u : Bool, noABA true false u → u = false by
              intro u; unfold noABA; cases u <;> decide) _ h
          have e55 : s 0 5 7 8 = true := by
            have h := c7
            rw [e120, e126] at h
            exact (show ∀ u : Bool, noABA u true false → u = true by
              intro u; unfold noABA; cases u <;> decide) _ h
          have h := c15
          rw [e126, e56, e55] at h
          exact (show ¬ noABA true false true by unfold noABA; decide) h
        | true =>
          have e114 : s 3 4 5 8 = true := by
            have h := c3
            rw [e78, e120] at h
            exact (show ∀ u : Bool, noABA true u true → u = true by
              intro u; unfold noABA; cases u <;> decide) _ h
          have e98 : s 2 3 5 8 = true := by
            have h := c2
            rw [e78, e114] at h
            exact (show ∀ u : Bool, noABA true u true → u = true by
              intro u; unfold noABA; cases u <;> decide) _ h
          have e124 : s 4 5 7 8 = false := by
            have h := c13
            rw [e120, e114] at h
            exact (show ∀ u : Bool, noABA (!u) true false → u = false by
              intro u; unfold noABA; cases u <;> decide) _ h
          have e90 : s 1 5 7 8 = true := by
            have h := c8
            rw [e120, e124] at h
            exact (show ∀ u : Bool, noABA u true false → u = true by
              intro u; unfold noABA; cases u <;> decide) _ h
          have e126 : s 5 6 7 8 = false := by
            have h := c9
            rw [e90, e124] at h
            exact (show ∀ u : Bool, noABA true false u → u = false by
              intro u; unfold noABA; cases u <;> decide) _ h
          have e55 : s 0 5 7 8 = true := by
            have h := c7
            rw [e120, e126] at h
            exact (show ∀ u : Bool, noABA u true false → u = true by
              intro u; unfold noABA; cases u <;> decide) _ h
          have h := c15
          rw [e126, e56, e55] at h
          exact (show ¬ noABA true false true by unfold noABA; decide) h
      | true =>
        have e101 : s 2 3 7 8 = true := by
          have h := c6
          rw [e81, e120] at h
          exact (show ∀ u : Bool, noABA true u true → u = true by
            intro u; unfold noABA; cases u <;> decide) _ h
        have e61 : s 1 2 3 8 = false := by
          have h := c12
          rw [e101, e81] at h
          exact (show ∀ u : Bool, noABA false true (!u) → u = false by
            intro u; unfold noABA; cases u <;> decide) _ h
        cases e78 : s 1 3 5 8 with
        | false =>
          have e98 : s 2 3 5 8 = true := by
            have h := c11
            rw [e78, e61] at h
            exact (show ∀ u : Bool, noABA (!u) false true → u = true by
              intro u; unfold noABA; cases u <;> decide) _ h
          have e114 : s 3 4 5 8 = true := by
            have h := c2
            rw [e78, e98] at h
            exact (show ∀ u : Bool, noABA false true u → u = true by
              intro u; unfold noABA; cases u <;> decide) _ h
          have e124 : s 4 5 7 8 = false := by
            have h := c13
            rw [e120, e114] at h
            exact (show ∀ u : Bool, noABA (!u) true false → u = false by
              intro u; unfold noABA; cases u <;> decide) _ h
          have e90 : s 1 5 7 8 = true := by
            have h := c8
            rw [e120, e124] at h
            exact (show ∀ u : Bool, noABA u true false → u = true by
              intro u; unfold noABA; cases u <;> decide) _ h
          have e126 : s 5 6 7 8 = false := by
            have h := c9
            rw [e90, e124] at h
            exact (show ∀ u : Bool, noABA true false u → u = false by
              intro u; unfold noABA; cases u <;> decide) _ h
          have e55 : s 0 5 7 8 = true := by
            have h := c7
            rw [e120, e126] at h
            exact (show ∀ u : Bool, noABA u true false → u = true by
              intro u; unfold noABA; cases u <;> decide) _ h
          have h := c15
          rw [e126, e56, e55] at h
          exact (show ¬ noABA true false true by unfold noABA; decide) h
        | true =>
          have e114 : s 3 4 5 8 = true := by
            have h := c3
            rw [e78, e120] at h
            exact (show ∀ u : Bool, noABA true u true → u = true by
              intro u; unfold noABA; cases u <;> decide) _ h
          have e98 : s 2 3 5 8 = true := by
            have h := c2
            rw [e78, e114] at h
            exact (show ∀ u : Bool, noABA true u true → u = true by
              intro u; unfold noABA; cases u <;> decide) _ h
          have e124 : s 4 5 7 8 = false := by
            have h := c13
            rw [e120, e114] at h
            exact (show ∀ u : Bool, noABA (!u) true false → u = false by
              intro u; unfold noABA; cases u <;> decide) _ h
          have e90 : s 1 5 7 8 = true := by
            have h := c8
            rw [e120, e124] at h
            exact (show ∀ u : Bool, noABA u true false → u = true by
              intro u; unfold noABA; cases u <;> decide) _ h
          have e126 : s 5 6 7 8 = false := by
            have h := c9
            rw [e90, e124] at h
            exact (show ∀ u : Bool, noABA true false u → u = false by
              intro u; unfold noABA; cases u <;> decide) _ h
          have e55 : s 0 5 7 8 = true := by
            have h := c7
            rw [e120, e126] at h
            exact (show ∀ u : Bool, noABA u true false → u = true by
              intro u; unfold noABA; cases u <;> decide) _ h
          have h := c15
          rw [e126, e56, e55] at h
          exact (show ¬ noABA true false true by unfold noABA; decide) h
    | true =>
      have e81 : s 1 3 7 8 = true := by
        have h := c4
        rw [e46, e120] at h
        exact (show ∀ u : Bool, noABA true u true → u = true by
          intro u; unfold noABA; cases u <;> decide) _ h
      have e101 : s 2 3 7 8 = true := by
        have h := c6
        rw [e81, e120] at h
        exact (show ∀ u : Bool, noABA true u true → u = true by
          intro u; unfold noABA; cases u <;> decide) _ h
      have e61 : s 1 2 3 8 = false := by
        have h := c12
        rw [e101, e81] at h
        exact (show ∀ u : Bool, noABA false true (!u) → u = false by
          intro u; unfold noABA; cases u <;> decide) _ h
      have e11 : s 0 1 3 8 = false := by
        have h := c1
        rw [e61, e81] at h
        exact (show ∀ u : Bool, noABA u false true → u = false by
          intro u; unfold noABA; cases u <;> decide) _ h
      have e21 : s 0 1 7 8 = false := by
        have h := c10
        rw [e46, e11] at h
        exact (show ∀ u : Bool, noABA true (!u) true → u = false by
          intro u; unfold noABA; cases u <;> decide) _ h
      have e56 : s 0 6 7 8 = true := by
        have h := c0
        rw [e21, e46] at h
        exact (show ∀ u : Bool, noABA false true u → u = true by
          intro u; unfold noABA; cases u <;> decide) _ h
      have e121 : s 3 6 7 8 = true := by
        have h := c14
        rw [e56, e46] at h
        exact (show ∀ u : Bool, noABA (!u) false true → u = true by
          intro u; unfold noABA; cases u <;> decide) _ h
      cases e78 : s 1 3 5 8 with
      | false =>
        have e98 : s 2 3 5 8 = true := by
          have h := c11
          rw [e78, e61] at h
          exact (show ∀ u : Bool, noABA (!u) false true → u = true by
            intro u; unfold noABA; cases u <;> decide) _ h
        have e114 : s 3 4 5 8 = true := by
          have h := c2
          rw [e78, e98] at h
          exact (show ∀ u : Bool, noABA false true u → u = true by
            intro u; unfold noABA; cases u <;> decide) _ h
        have e124 : s 4 5 7 8 = false := by
          have h := c13
          rw [e120, e114] at h
          exact (show ∀ u : Bool, noABA (!u) true false → u = false by
            intro u; unfold noABA; cases u <;> decide) _ h
        have e90 : s 1 5 7 8 = true := by
          have h := c8
          rw [e120, e124] at h
          exact (show ∀ u : Bool, noABA u true false → u = true by
            intro u; unfold noABA; cases u <;> decide) _ h
        have e126 : s 5 6 7 8 = false := by
          have h := c9
          rw [e90, e124] at h
          exact (show ∀ u : Bool, noABA true false u → u = false by
            intro u; unfold noABA; cases u <;> decide) _ h
        have e55 : s 0 5 7 8 = true := by
          have h := c7
          rw [e120, e126] at h
          exact (show ∀ u : Bool, noABA u true false → u = true by
            intro u; unfold noABA; cases u <;> decide) _ h
        have h := c15
        rw [e126, e56, e55] at h
        exact (show ¬ noABA true false true by unfold noABA; decide) h
      | true =>
        have e114 : s 3 4 5 8 = true := by
          have h := c3
          rw [e78, e120] at h
          exact (show ∀ u : Bool, noABA true u true → u = true by
            intro u; unfold noABA; cases u <;> decide) _ h
        have e98 : s 2 3 5 8 = true := by
          have h := c2
          rw [e78, e114] at h
          exact (show ∀ u : Bool, noABA true u true → u = true by
            intro u; unfold noABA; cases u <;> decide) _ h
        have e124 : s 4 5 7 8 = false := by
          have h := c13
          rw [e120, e114] at h
          exact (show ∀ u : Bool, noABA (!u) true false → u = false by
            intro u; unfold noABA; cases u <;> decide) _ h
        have e90 : s 1 5 7 8 = true := by
          have h := c8
          rw [e120, e124] at h
          exact (show ∀ u : Bool, noABA u true false → u = true by
            intro u; unfold noABA; cases u <;> decide) _ h
        have e126 : s 5 6 7 8 = false := by
          have h := c9
          rw [e90, e124] at h
          exact (show ∀ u : Bool, noABA true false u → u = false by
            intro u; unfold noABA; cases u <;> decide) _ h
        have e55 : s 0 5 7 8 = true := by
          have h := c7
          rw [e120, e126] at h
          exact (show ∀ u : Bool, noABA u true false → u = true by
            intro u; unfold noABA; cases u <;> decide) _ h
        have h := c15
        rw [e126, e56, e55] at h
        exact (show ¬ noABA true false true by unfold noABA; decide) h
