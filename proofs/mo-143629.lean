import OMAStatements.S_mo_143629
import Mathlib

/-!
Each block contributes two letters and ends in false. Peel off the first pair
in the converse direction and shift the odd indices by two.
-/

open OMA.S_mo_143629 in
theorem OMA.solution : type_of% @OMA.S_mo_143629.main := by
  have shift (a b : Bool) (w : List Bool) (k : ℕ)
      (h : 2 * (k + 1) + 1 < (a :: b :: w).length) :
      (a :: b :: w)[2 * (k + 1) + 1] = w[2 * k + 1]'(by simp at h; omega) := by
    have aux (i : ℕ) (hi : i = 2 * k + 1 + 2) (hi' : i < (a :: b :: w).length) :
        (a :: b :: w)[i] = w[2 * k + 1]'(by simp at h; omega) := by
      subst i
      rfl
    exact aux _ (by omega) h
  intro w
  constructor
  · rintro ⟨L, rfl, hL⟩
    induction L with
    | nil => simp
    | cons x L ih =>
      have hx : x = [true, false] ∨ x = [false, false] := hL x (by simp)
      obtain ⟨a, rfl⟩ : ∃ a : Bool, x = [a, false] := by
        rcases hx with rfl | rfl
        · exact ⟨true, rfl⟩
        · exact ⟨false, rfl⟩
      obtain ⟨⟨m, hm⟩, ht⟩ := ih (fun y hy => hL y (by simp [hy]))
      change Even (L.flatten.length + 1 + 1) ∧
        ∀ k (h : 2 * k + 1 < (a :: false :: L.flatten).length),
          (a :: false :: L.flatten)[2 * k + 1] = false
      refine ⟨⟨m + 1, by omega⟩, ?_⟩
      rintro (_ | k) h
      · rfl
      · exact (shift a false _ k h).trans (ht k _)
  · induction w using List.twoStepInduction with
    | nil => exact fun _ => Language.nil_mem_kstar _
    | singleton a => simp
    | cons_cons a b w ih =>
      rintro ⟨⟨m, hm⟩, ht⟩
      simp only [List.length_cons] at hm
      have hb : b = false := ht 0 (by simp)
      subst b
      obtain ⟨L, hL, hmem⟩ := ih ⟨⟨m - 1, by omega⟩, fun k hk => by
        have h : 2 * (k + 1) + 1 < (a :: false :: w).length := by simp; omega
        exact (shift a false w k h).symm.trans (ht _ h)⟩
      refine ⟨[a, false] :: L, by simp [hL], ?_⟩
      intro y hy
      rcases List.mem_cons.mp hy with rfl | hy
      · change [a, false] = [true, false] ∨ [a, false] = [false, false]
        cases a <;> simp
      · exact hmem y hy
