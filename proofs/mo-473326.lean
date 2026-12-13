import OMAStatements.S_mo_473326
import Mathlib

/-!
Induct with an arbitrary assignment. Interleave conjunction witnesses, prefix choices, and pair the index with the input for universal quantifiers.
-/

open OMA.S_mo_473326 in
theorem OMA.solution : type_of% @OMA.S_mo_473326.main := by
  have aux {k : ℕ} (p : ArithNNF k) (ρ : Fin k → ℕ) :
      (∃ f, Tracks f ρ p) ↔ evalNNF ρ p := by
    induction p with
    | eq s t => simp [Tracks, evalNNF]
    | neq s t => simp [Tracks, evalNNF]
    | and p q hp hq =>
      rw [evalNNF, ← hp ρ, ← hq ρ]
      constructor
      · rintro ⟨f, hf⟩
        rw [Tracks] at hf
        exact ⟨⟨_, hf.1⟩, ⟨_, hf.2⟩⟩
      · rintro ⟨⟨f,hf⟩, ⟨g,hg⟩⟩
        refine ⟨fun n => if n % 2 = 0 then f (n/2) else g (n/2), ?_⟩
        rw [Tracks]
        constructor
        · convert hf using 1
          funext x
          rw [if_pos (by omega), show 2*x/2 = x by omega]
        · convert hg using 1
          funext x
          rw [if_neg (by omega), show (2*x+1)/2 = x by omega]
    | or p q hp hq =>
      rw [evalNNF, ← hp ρ, ← hq ρ]
      constructor
      · rintro ⟨f, hf⟩
        rw [Tracks] at hf
        exact hf.imp (fun h => ⟨_, h.2⟩) (fun h => ⟨_, h.2⟩)
      · rintro (⟨f,h⟩ | ⟨f,h⟩)
        · exact ⟨fun x => Nat.casesOn (motive := fun _ => ℕ) x 0 f, by rw [Tracks]; exact Or.inl ⟨rfl, h⟩⟩
        · exact ⟨fun x => Nat.casesOn (motive := fun _ => ℕ) x 1 f, by rw [Tracks]; exact Or.inr ⟨rfl, h⟩⟩
    | ex p ih =>
      rw [evalNNF]
      constructor
      · rintro ⟨f,h⟩
        rw [Tracks] at h
        exact ⟨f 0, (ih _).mp ⟨_, h⟩⟩
      · rintro ⟨n,h⟩
        obtain ⟨f,hf⟩ := (ih _).mpr h
        exact ⟨fun x => Nat.casesOn (motive := fun _ => ℕ) x n f, by rw [Tracks]; exact hf⟩
    | all p ih =>
      rw [evalNNF]
      constructor
      · rintro ⟨f,h⟩ n
        rw [Tracks] at h
        exact (ih _).mp ⟨_, h n⟩
      · intro h
        choose f hf using fun n => (ih _).mpr (h n)
        refine ⟨fun x => f x.unpair.1 x.unpair.2, ?_⟩
        rw [Tracks]
        intro n
        simpa only [Nat.unpair_pair] using hf n
  exact fun p => aux p Fin.elim0
