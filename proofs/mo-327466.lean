import OMAStatements.S_mo_327466
import Mathlib

/-!
Proof trees are exactly the inductive closure: a tree gives membership in every rule-closed
set by induction on the tree, and the set of provable elements is itself rule-closed.
Definition expressions map to proof trees with the operation rules and back, by induction.
-/

theorem OMA.solution : type_of% @OMA.S_mo_327466.main := by
  refine ⟨?_, ?_⟩
  · intro A G R a
    constructor
    · rintro ⟨t⟩ C hG hC
      induction t with
      | @ax b h => exact hG h
      | @step n p b hR _ ih => exact hC n p b hR ih
    · intro h
      exact h {b | Nonempty (OMA.S_mo_327466.ProofTree G R b)}
        (fun b hb => show Nonempty (OMA.S_mo_327466.ProofTree G R b) from ⟨.ax hb⟩)
        (fun n p b hR hp => show Nonempty (OMA.S_mo_327466.ProofTree G R b) from
          ⟨.step hR (fun i => Classical.choice (hp i))⟩)
  · intro A G Op arity act a
    constructor
    · rintro ⟨e, rfl⟩
      induction e with
      | primitive g => exact ⟨.ax g.2⟩
      | apply o e ih =>
        show Nonempty (OMA.S_mo_327466.ProofTree G (OMA.S_mo_327466.OperationRule act)
          (act o fun i => (e i).value act))
        exact ⟨.step (OMA.S_mo_327466.OperationRule.intro o (fun i => (e i).value act))
          (fun i => Classical.choice (ih i))⟩
    · rintro ⟨t⟩
      induction t with
      | @ax b h => exact ⟨.primitive ⟨b, h⟩, rfl⟩
      | @step n p b hR _ ih =>
        cases hR with
        | intro o q =>
          choose e he using ih
          exact ⟨.apply o e, by
            show act o (fun i => (e i).value act) = act o q
            congr 1
            funext i
            exact he i⟩
