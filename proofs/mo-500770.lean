import OMAStatements.S_mo_500770
import Mathlib

/-!
Take the two-arrow Kronecker quiver with the source distinguished.
Only the empty path returns to the source, so the proposed complement
vanishes there and cannot have positive defect.
-/

open OMA.S_mo_500770 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_500770.main) := by
  intro h
  let Q : Arrows 2 := fun i j => if i < j then 2 else 0
  have ha : Acyclic Q := by
    intro i j
    by_cases hij : i < j <;> simp [Q, hij]
  have hr : IsAffineRoot Q (fun _ => 1) := by
    refine ⟨fun _ => Nat.zero_lt_one, ?_, ?_⟩
    · intro i
      fin_cases i <;> norm_num [Fin.sum_univ_two, Q]
    · intro i j
      by_cases hij : i = j
      · subst j
        exact Relation.EqvGen.refl _
      apply Relation.EqvGen.rel
      rcases lt_or_gt_of_ne hij with hlt | hgt
      · simp [Q, hlt]
      · simp [Q, hgt]
  obtain ⟨I, ⟨_, _, hd, he⟩, _⟩ := h ℂ 2 Q (fun _ => 1) 0 ha hr rfl
  let _ := toQuiver Q
  let _ : Unique (Quiver.Path (0 : Fin 2) 0) :=
    { default := .nil
      uniq := by
        intro p
        cases p with
        | nil => rfl
        | @cons b _ _ a =>
          change Fin (Q b 0) at a
          have hb := a.isLt
          simp [Q] at hb }
  have hp : dim (projective ℂ Q 0) 0 = 1 := by
    change Module.finrank ℂ (Quiver.Path (0 : Fin 2) 0 →₀ ℂ) = 1
    rw [Module.finrank_finsupp_self, Fintype.card_unique]
  have hs := he 0
  change dim (projective ℂ Q 0) 0 + dim I 0 = 1 at hs
  rw [hp] at hs
  norm_num [defect, Fin.sum_univ_two, Q] at hd
  omega
