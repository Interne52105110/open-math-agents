import OMAStatements.S_mo_279122
import Mathlib

/-!
Induct on finite unions and on the finite exceptional set.
Removing each exceptional point can only increase the value.
-/

theorem OMA.solution : type_of% @OMA.S_mo_279122.main := by
  classical
  intro X L _ A mono hu
  constructor
  · have eq (s : Finset (Set X)) (hs : s.Nonempty) : A (⋃ U ∈ s, U) = s.sup A := by
      induction s using Finset.induction_on with
      | empty => simp at hs
      | @insert U s _ ih =>
        by_cases h : s.Nonempty
        · rw [Finset.set_biUnion_insert, hu, ih h, Finset.sup_insert]
        · simp [Finset.not_nonempty_iff_eq_empty.mp h]
    intro s hs
    exact ⟨eq s hs, fun _ hw => (mono hw).trans_eq (eq s hs)⟩
  · rintro hp 𝒥 I I' hi hi' ⟨F, hF⟩
    apply le_antisymm
    · exact sup_le (le_iSup₂_of_le I hi le_rfl) (le_iSup₂_of_le I' hi' le_rfl)
    rw [← hu]
    refine iSup₂_le fun J _ => ?_
    have aux (s : Finset X) (U : Set X) : A U ≤ A (U \ (s : Set X)) := by
      induction s using Finset.induction_on generalizing U with
      | empty => simp
      | @insert x s _ ih =>
        apply (hp U x).trans
        apply (ih (U \ {x})).trans
        apply mono
        intro y hy
        refine ⟨hy.1.1, ?_⟩
        intro hm
        rcases Finset.mem_insert.mp hm with he | he
        · exact hy.1.2 he
        · exact hy.2 he
    exact (aux F J).trans (mono fun x hx => hF x hx.2)
