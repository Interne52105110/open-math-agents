import OMAStatements.S_mo_352521
import Mathlib

/-!
Pick another vertex `w`. A walk from the isolated vertex `v` to `w` starts with an edge at `v`, so `v` has positive degree.
-/

theorem OMA.solution : type_of% @OMA.S_mo_352521.main := by
  intro V _ _ G _ hc hv hconn
  obtain ⟨v, hv⟩ := hv
  obtain ⟨w, hw⟩ := Fintype.exists_ne_of_one_lt_card (by omega : 1 < Fintype.card V) v
  obtain ⟨p⟩ := hconn.preconnected v w
  cases p with
  | nil => exact hw rfl
  | cons h _ =>
    have hpos := (G.degree_pos_iff_exists_adj v).2 ⟨_, h⟩
    omega
