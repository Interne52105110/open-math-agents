import OMAStatements.S_mo_405454
import Mathlib

/-!
Part 1: take the partial suprema of the sequence; they stay integrable and below `u` by the lattice
hypothesis, they form a monotone sequence, so their pointwise supremum is integrable by the monotone
hypothesis, and it is the least upper bound of the family. Part 2: the sequence `u - n` is integrable,
below `u`, and has no lower bound.
-/

theorem OMA.solution : type_of% @OMA.S_mo_405454.main := by
  intro I u hu hsup hmono
  refine ⟨fun f hf => ?_, ?_⟩
  · have hh : ∀ n, OMA.S_mo_405454.HK I (partialSups f n) ∧ partialSups f n ≤ u := by
      intro n
      induction n with
      | zero => rw [partialSups_zero]; exact hf 0
      | succ n ih =>
        have e : partialSups f (n + 1) = partialSups f n ⊔ f (n + 1) := partialSups_succ f n
        rw [e]
        exact ⟨hsup _ _ ih.1 (hf (n + 1)).1 ih.2 (hf (n + 1)).2, sup_le ih.2 (hf (n + 1)).2⟩
    have hbdd : ∀ x, BddAbove (Set.range fun m => partialSups f m x) := by
      intro x
      refine ⟨u x, ?_⟩
      rintro _ ⟨m, rfl⟩
      exact (hh m).2 x
    refine ⟨fun x => ⨆ n, partialSups f n x, hmono _ (partialSups f).monotone hh, ?_, ?_, ?_⟩
    · intro x
      exact ciSup_le fun n => (hh n).2 x
    · rintro _ ⟨n, rfl⟩ x
      exact le_trans (le_partialSups f n x) (le_ciSup (hbdd x) n)
    · intro w hw x
      have hw' : ∀ n, f n ≤ w := fun n => hw ⟨n, rfl⟩
      exact ciSup_le fun n => partialSups_le f n w (fun j _ => hw' j) x
  · refine ⟨fun n x => u x - n, fun n => ⟨?_, ?_⟩, ?_⟩
    · exact hu.sub (BoxIntegral.integrable_const (n : ℝ))
    · intro x
      exact sub_le_self _ (Nat.cast_nonneg n)
    · rintro ⟨w, hw⟩
      obtain ⟨n, hn⟩ := exists_nat_gt (u (fun _ => 0) - w (fun _ => 0))
      have h1 : w ≤ fun x => u x - n := hw ⟨n, rfl⟩
      have h2 := h1 (fun _ => 0)
      linarith
