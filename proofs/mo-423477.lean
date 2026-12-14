import OMAStatements.S_mo_423477
import Mathlib

/-!
Positive degrees bound word lengths, so filter a finite list of bounded words.
A differential with no empty generator term never produces an empty word.
Multiplication by a primitive of the unit gives primitives for all cycles.
-/

open OMA.S_mo_423477 in
theorem OMA.solution : type_of% @OMA.S_mo_423477.main := by
  classical
  have aux (n : ℕ) (d : Fin n → FreeAlg n) (hd : ∀ i, [] ∉ d i) :
      (∀ p, parityIn [] (dAlg d p) = false) ∧ ¬ ∃ p, AlgEq (dAlg d p) [[]] := by
    have hp (p : FreeAlg n) : parityIn [] (dAlg d p) = false := by
      have ha : [] ∉ dAlg d p := by
        intro h
        obtain ⟨w, -, hw⟩ := List.mem_flatMap.mp h
        cases w with
        | nil => simp [dWord] at hw
        | cons i w => simp [dWord, freeMul, hd] at hw
      generalize dAlg d p = l at *
      induction l with
      | nil => rfl
      | cons a l ih =>
        simp only [List.mem_cons, not_or] at ha
        simp [parityIn, Ne.symm ha.1, ih ha.2]
    refine ⟨hp, ?_⟩
    rintro ⟨p, h⟩
    have he := h []
    rw [hp] at he
    contradiction
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro A D
    refine ⟨⟨fun h => h _ D.d_one, ?_⟩, ?_⟩
    · rintro ⟨e, he⟩ z hz
      exact ⟨D.mul z e, by rw [D.d_leibniz, hz, he, D.zero_mul, D.zero_add, D.mul_one]⟩
    · rintro ⟨e, he⟩ ⟨a⟩
      have h := a.eval_d e
      rw [he, a.eval_one] at h
      contradiction
  · intro n deg hd
    have len (w : List (Fin n)) : w.length ≤ wordDeg deg w := by
      induction w with
      | nil => exact le_rfl
      | cons i w ih =>
        rw [List.length_cons, wordDeg]
        have := hd i
        omega
    refine ⟨len, ?_, ?_⟩
    · intro w
      exact ⟨fun h => List.length_eq_zero_iff.mp (by have := len w; omega), by rintro rfl; rfl⟩
    · intro N
      have bound (m : ℕ) : ∃ L : List (List (Fin n)), ∀ w, w.length ≤ m → w ∈ L := by
        induction m with
        | zero =>
          refine ⟨[[]], fun w h => ?_⟩
          simp [List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero h)]
        | succ m ih =>
          obtain ⟨L, h⟩ := ih
          refine ⟨[] :: (List.finRange n).flatMap (fun i => L.map (List.cons i)), ?_⟩
          rintro (_ | ⟨i,w⟩) hw
          · simp
          · exact List.mem_cons_of_mem _ (List.mem_flatMap.mpr
              ⟨i, by simp, List.mem_map.mpr ⟨w, h w (by simpa using hw), rfl⟩⟩)
      obtain ⟨L,h⟩ := bound N
      refine ⟨L.filter (fun w => decide (wordDeg deg w = N)), fun w => ?_⟩
      simp only [List.mem_filter, decide_eq_true_eq]
      exact ⟨And.right, fun e => ⟨h w (e ▸ len w), e⟩⟩
  · intro n deg d hd h
    apply aux
    intro i hi
    have := h i [] hi
    rw [wordDeg] at this
    have := hd i
    omega
  · exact ⟨fun _ => le_rfl, by simp, (aux 1 (fun _ => []) (by simp)).2,
      by simp [wordDeg], ⟨[[0]], fun _ => rfl⟩⟩
