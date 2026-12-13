import OMAStatements.S_mo_495083
import Mathlib

/-!
Transport degrees and edges by the graph isomorphism.
Reindex the multiset of degrees along its underlying equivalence.
-/

theorem OMA.solution : type_of% @OMA.S_mo_495083.main := by
  intro V W _ _ _ _ G H _ _ φ
  refine ⟨fun v => φ.degree_eq v, ?_, φ.card_edgeFinset_eq.symm, ?_⟩
  · intro d
    constructor
    · intro h w
      obtain ⟨v, rfl⟩ := φ.surjective w
      exact (φ.degree_eq v).trans (h v)
    · intro h v
      exact (φ.degree_eq v).symm.trans (h (φ v))
  · rw [← Finset.map_univ_equiv φ.toEquiv, Finset.map_val, Multiset.map_map]
    exact congrArg (fun f : V → ℕ => Finset.univ.val.map f) (funext fun v => φ.degree_eq v)
