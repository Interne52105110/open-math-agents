import OMAStatements.S_mo_227807
import Mathlib

/-!
Adjoin a commuting element. Applying the commutation criterion twice shows the enlarged algebra is commutative.
-/

theorem OMA.solution : type_of% @OMA.S_mo_227807.main := by
  intro R M _ _ _ A ha
  constructor
  · intro h x
    refine ⟨fun hx => ?_, fun hx a ha' => ha a ha' x hx⟩
    let s := insert x (A : Set M)
    have hs : ∀ a ∈ s, ∀ b ∈ s, Commute a b := by
      rintro a (rfl | ha') b (rfl | hb)
      · exact rfl
      · exact (hx b hb).symm
      · exact hx a ha'
      · exact ha a ha' b hb
    have he : Algebra.adjoin R s = A := by
      apply h
      · intro a ha' b hb
        apply Algebra.commute_of_mem_adjoin_of_forall_mem_commute hb
        intro c hc
        exact (Algebra.commute_of_mem_adjoin_of_forall_mem_commute ha' (hs c hc)).symm
      · exact fun a ha' => Algebra.subset_adjoin (Set.mem_insert_of_mem x ha')
    rw [← he]
    exact Algebra.subset_adjoin (Set.mem_insert x _)
  · intro h B hb hab
    exact le_antisymm (fun x hx => (h x).mp fun a ha' => hb a (hab ha') x hx) hab
