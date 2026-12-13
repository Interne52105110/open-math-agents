import OMAStatements.S_mo_330509
import Mathlib

/-!
Sum the unit degrees over the vertices and apply the handshake lemma.
-/

open OMA.S_mo_330509 in
theorem OMA.solution : type_of% @OMA.S_mo_330509.main := by
  classical
  intro n G h
  change ∀ v, G.degree v = 1 at h
  change 2 * G.edgeFinset.card = n
  rw [← G.sum_degrees_eq_twice_card_edges]
  simp [h]
