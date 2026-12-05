import OMAStatements.S_mo_72007
import Mathlib

/-!
Every clause is a direct check. Compatible sections on a nonempty family are all equal, so the
common value glues. For the cocycle take `z = 1`: no point of `Fin 3` avoids three distinct
indices, so `z` is a section, while any `b` vanishes on pairs (the third index is a witness
point), so `z` cannot be a coboundary. Increasing quadruples in `Fin 3` and triples in `Fin 2`
do not exist.
-/

open OMA.S_mo_72007 in
theorem OMA.solution : type_of% @OMA.S_mo_72007.main := by
  have hA : ∀ i, IsOpen (A i) := by
    intro i
    show A i = ∅ ∨ none ∈ A i
    right
    show (none : X) ≠ some i
    simp
  have key : ∀ x : X, x ∈ A 0 ∨ x ∈ A 1 := by
    intro x
    rcases x with _ | j
    · left
      simp [A]
    · by_cases h : j = 0
      · right
        simp [A, h]
      · left
        simp [A, h]
  have key3 : ∀ i j k p : Fin 3, i < j → j < k → p ≠ i → p ≠ j → p ≠ k → False := by decide
  have key4 : ∀ i j k l : Fin 3, i < j → j < k → k < l → False := by decide
  have key2 : ∀ i j k : Fin 2, i < j → j < k → False := by decide
  refine ⟨?_, ?_, hA, fun i => hA (t i), ?_, ?_, fun _ => Set.Subset.rfl, ?_⟩
  · rintro S ⟨U0, hU0⟩ - f hF hconst
    refine ⟨f U0, ⟨?_, fun U hU => hconst U0 hU0 U hU⟩, fun v hv => hv.2 U0 hU0⟩
    show ∀ p : Fin 3, some p ∈ ⋃₀ S → f U0 = 0
    rintro p ⟨U, hU, hpU⟩
    rw [hconst U0 hU0 U hU]
    exact (show ∀ p : Fin 3, some p ∈ U → f U = 0 from hF U hU) p hpU
  · intro s v
    exact Iff.rfl
  · refine Set.eq_univ_of_forall fun x => ?_
    rw [Set.mem_iUnion]
    rcases key x with h | h
    exacts [⟨0, h⟩, ⟨1, h⟩]
  · refine Set.eq_univ_of_forall fun x => ?_
    rw [Set.mem_iUnion]
    rcases key x with h | h
    exacts [⟨0, h⟩, ⟨1, h⟩]
  · refine ⟨fun _ _ _ => 1, ?_, ?_, ?_, ?_⟩
    · intro i j k hij hjk p hp
      exfalso
      have h0 : some p ≠ some i := hp i (by simp)
      have h1 : some p ≠ some j := hp j (by simp)
      have h2 : some p ≠ some k := hp k (by simp)
      exact key3 i j k p hij hjk (fun e => h0 (congrArg some e))
        (fun e => h1 (congrArg some e)) (fun e => h2 (congrArg some e))
    · intro i j k l hij hjk hkl
      exfalso
      exact key4 i j k l hij hjk hkl
    · rintro ⟨b, hb, hz⟩
      have e : (1 : ℤ) = b 1 2 - b 0 2 + b 0 1 := hz 0 1 2 (by decide) (by decide)
      have b01 : b 0 1 = 0 := hb 0 1 (by decide) 2 (by simp [A])
      have b02 : b 0 2 = 0 := hb 0 2 (by decide) 1 (by simp [A])
      have b12 : b 1 2 = 0 := hb 1 2 (by decide) 0 (by simp [A])
      omega
    · intro i j k hij hjk
      exfalso
      exact key2 i j k hij hjk
