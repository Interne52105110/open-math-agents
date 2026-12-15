import OMAStatements.S_mo_380427
import Mathlib

/-!
Mutation flips the incident entries and adds an antisymmetric correction.
At disconnected vertices each correction is unchanged by the other mutation.
Check the concrete integer matrices by finite reduction.
-/

open OMA.S_mo_380427 in
theorem OMA.solution : type_of% @OMA.S_mo_380427.main := by
  refine ⟨?_, ?_, ⟨?_, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro n B k h
    constructor
    · intro i j
      unfold mutate
      simp only [or_comm]
      rw [h i j, h k j, h i k]
      split
      · rfl
      · simp only [neg_neg]
        ring
    · funext i j
      simp only [mutate, true_or, or_true, ↓reduceIte, neg_neg]
      split
      · exact neg_neg _
      · ring
  · intro n B k l h z ne
    have z' : B l k = 0 := by rw [h, z, neg_zero]
    have row (a b : Fin n) (hab : a ≠ b) (hz : B a b = 0) (x : Fin n) :
        mutate B a b x = B b x ∧ mutate B a x b = B x b := by
      have hz' : B b a = 0 := by rw [h, hz, neg_zero]
      by_cases hx : x = a
      · subst x
        simp [mutate, hz, hz']
      · simp [mutate, hx, hab.symm, hz, hz', intPosPart]
    funext i j
    have expand (A : Fin n → Fin n → ℤ) (a : Fin n) : mutate A a i j =
        if i = a ∨ j = a then -A i j else A i j +
          (intPosPart (A i a) * intPosPart (A a j) -
           intPosPart (-A i a) * intPosPart (-A a j)) := rfl
    rw [expand (mutate B k) l, expand (mutate B l) k,
      (row k l ne z i).2, (row k l ne z j).1,
      (row l k ne.symm z' i).2, (row l k ne.symm z' j).1]
    unfold mutate
    by_cases hi : i = k
    · subst i
      simp [ne, z, intPosPart]
      split <;> omega
    by_cases hj : j = k
    · subst j
      simp [ne, z', intPosPart]
      split <;> omega
    by_cases hi' : i = l
    · subst i
      simp [ne.symm, z', intPosPart]
      split <;> omega
    by_cases hj' : j = l
    · subst j
      simp [ne.symm, z, intPosPart]
      split <;> omega
    simp [hi, hj, hi', hj']
    ring
  · unfold IsSkewSymm
    decide
  · decide +kernel
  · intros
    unfold det2
    ring
  · unfold IsSkewSymm
    decide
  · unfold IsSkewSymm
    decide
  · funext i j
    revert i j
    decide
  · funext i j
    revert i j
    decide
  · decide
  · decide
