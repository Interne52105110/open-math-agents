import OMAStatements.S_mo_195664
import Mathlib

/-!
The statement is false. Take m = 1, S = {u} with u = 1 and p = 2. Every point of the
cell is in the simplex of dimension 0, so it equals u; hence no set of 2 points lies in
the cell.
-/

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_195664.main) := by
  intro h
  have hu : OMA.S_mo_195664.simplex (fun _ : Fin 1 => (1 : ℝ)) := by
    unfold OMA.S_mo_195664.simplex
    exact ⟨fun _ => one_pos, by simp⟩
  obtain ⟨T, r, hT, hTc, -⟩ := h 1 one_pos {fun _ => 1}
    (by
      intro x hx
      rw [Finset.mem_singleton] at hx
      rw [hx]
      exact hu)
    _ (Finset.mem_singleton_self _) 2 two_pos
  have hsub : T ⊆ {fun _ => 1} := by
    intro w hw
    rw [Finset.mem_singleton]
    have hc := hTc w hw
    unfold OMA.S_mo_195664.cell OMA.S_mo_195664.simplex at hc
    have hs := hc.1.2
    rw [Fin.sum_univ_one] at hs
    funext i
    rw [Subsingleton.elim i 0]
    exact hs
  have := Finset.card_le_card hsub
  rw [hT, Finset.card_singleton] at this
  omega
