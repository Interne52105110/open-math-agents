import OMAStatements.S_mo_427458
import Mathlib

/-!
The large completion has at most one element (every member is the zero function), while the small
completion has two distinct elements: the zero family and the family taking value 1 exactly on the
words containing a letter 1. Hence no bijection exists.
-/

theorem OMA.solution : type_of% @OMA.S_mo_427458.main := by
  classical
  have hO : ∀ n (w : OMA.S_mo_427458.Word n),
      (∃ i : Fin (n+1), (Fin.snoc w 0 : OMA.S_mo_427458.Word (n+1)) i = 1) ↔ ∃ j, w j = 1 := by
    intro n w
    constructor
    · rintro ⟨i, hi⟩
      induction i using Fin.lastCases with
      | last =>
        rw [Fin.snoc_last] at hi
        exact absurd hi (by decide)
      | cast j =>
        rw [Fin.snoc_castSucc] at hi
        exact ⟨j, hi⟩
    · rintro ⟨j, hj⟩
      refine ⟨j.castSucc, ?_⟩
      rw [Fin.snoc_castSucc]
      exact hj
  obtain ⟨z, o, hzo⟩ : ∃ z o : OMA.S_mo_427458.smallCompletion, z ≠ o := by
    unfold OMA.S_mo_427458.smallCompletion
    refine ⟨⟨fun _ _ => 0, fun _ => rfl, fun _ => rfl⟩,
      ⟨fun n w => if ∃ i, w i = 1 then 1 else 0, ?_, ?_⟩, ?_⟩
    · intro n
      exact if_neg (by rintro ⟨i, hi⟩; exact (by decide : (0 : Fin 2) ≠ 1) hi)
    · intro n
      funext w
      exact if_congr (hO n w) rfl rfl
    · intro h
      have h2 : (0 : ZMod 2) = 1 := by
        have := congrArg (fun s => s.val 1 (fun _ => (1 : Fin 2))) h
        change (0 : ZMod 2) =
          if ∃ i : Fin 1, (fun _ : Fin 1 => (1 : Fin 2)) i = 1 then 1 else 0 at this
        rw [if_pos (⟨0, rfl⟩ : ∃ i : Fin 1, (fun _ : Fin 1 => (1 : Fin 2)) i = 1)] at this
        exact this
      exact absurd h2 (by decide)
  have hL : ∀ a b : OMA.S_mo_427458.largeCompletion, a = b := by
    unfold OMA.S_mo_427458.largeCompletion
    intro a b
    exact Subtype.ext (funext fun n => by rw [a.property.1 n, b.property.1 n])
  exact ⟨fun e => hzo (e.injective (hL _ _))⟩
