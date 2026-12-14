import OMAStatements.S_mo_364094
import Mathlib

/-!
With connectivity fixed, the edge count criterion for trees characterizes acyclicity.
-/

theorem OMA.solution : type_of% @OMA.S_mo_364094.main := by
  intro n G hc
  have ht := SimpleGraph.isTree_iff_connected_and_card (G := G)
  rw [Nat.card_fin] at ht
  exact ⟨fun ha => (ht.mp ⟨hc, ha⟩).2, fun he => (ht.mpr ⟨hc, he⟩).isAcyclic⟩
