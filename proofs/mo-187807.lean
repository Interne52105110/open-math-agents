import OMAStatements.S_mo_187807
import Mathlib

/-!
An integer shifted by one half has square at least one quarter. A zero sum of squares forces every coordinate to vanish.
-/

open OMA.S_mo_187807 in
theorem OMA.solution : type_of% @OMA.S_mo_187807.main := by
  have lower (α : Fin 3 → Bool) (k : Fin 3 → ℤ) (h : ∃ i, α i = false) :
      (1 / 4 : ℝ) ≤ diracEigSq α k := by
    obtain ⟨i, hi⟩ := h
    refine le_trans ?_ (Finset.single_le_sum
      (f := fun j => (shiftedMom α k j)^2) (fun _ _ => sq_nonneg _) (Finset.mem_univ i))
    simp only [shiftedMom, hi, Bool.false_eq_true, ↓reduceIte]
    rcases le_or_gt 0 (k i) with ha | ha
    · have : (0 : ℝ) ≤ k i := by exact_mod_cast ha
      nlinarith
    · have : (k i : ℝ) ≤ -1 := by exact_mod_cast (show k i ≤ -1 by omega)
      nlinarith
  have hz (k : Fin 3 → ℤ) : diracEigSq (fun _ => true) k = 0 ↔ k = 0 := by
    simp [diracEigSq, shiftedMom, Finset.sum_eq_zero_iff_of_nonneg
      (fun i _ => sq_nonneg (k i : ℝ)), funext_iff]
  refine ⟨lower, hz, fun α => ⟨?_, ?_⟩⟩
  · rintro ⟨k, hk⟩ i
    by_contra hi
    have := lower α k ⟨i, Bool.eq_false_iff.mpr hi⟩
    linarith
  · intro h
    rw [show α = fun _ => true from funext h]
    exact ⟨0, (hz 0).mpr rfl⟩
