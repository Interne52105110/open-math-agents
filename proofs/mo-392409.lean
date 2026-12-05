import OMAStatements.S_mo_392409
import Mathlib

/-!
A parity obstruction with N = 2, Y x = (x - 1, x + 1), α = c = 0 and a = (1, 0, 0, ...).
At step 0 the conditional law forces Z 0 0 ≠ Z 0 1, so X 1 = -Z 0 takes two distinct values.
At step 1 the fiber of X 1 0 has one point, and the identity reads 2 * k = 1 * 1, impossible.
-/

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_392409.main) := by
  classical
  intro h
  have hc : ∀ p : Fin 2 → Prop, OMA.S_mo_392409.count p =
      (if p 0 then 1 else 0) + (if p 1 then 1 else 0) := fun p =>
    (Finset.card_filter p Finset.univ).trans (Fin.sum_univ_two _)
  have hmean : ∀ x : ℝ, (∑ w : Fin 2, (if w = 0 then x - 1 else x + 1)) / ((2:ℕ):ℝ) = x := by
    intro x
    rw [Fin.sum_univ_two, if_pos rfl, if_neg (by decide)]
    push_cast
    ring
  obtain ⟨X, Z, hX0, hstep, hcount⟩ := h 2 (by norm_num)
    (fun x w => if w = 0 then x - 1 else x + 1) 0 0
    ⟨0, hmean 0, fun y hy => (hmean y).symm.trans hy⟩ (fun n => if n = 0 then 1 else 0)
    (summable_of_ne_finset_zero (s := {0}) (fun n hn => by
      rw [Finset.mem_singleton] at hn
      simp [hn]))
  have hA : 2 * OMA.S_mo_392409.count (fun w : Fin 2 => X 0 w = 0 ∧ Z 0 w ≤ -1) =
      OMA.S_mo_392409.count (fun w : Fin 2 => X 0 w = 0) *
      OMA.S_mo_392409.count (fun w : Fin 2 => (if w = 0 then (0:ℝ) - 1 else 0 + 1) ≤ -1) :=
    hcount 0 0 (-1)
  have c3 : OMA.S_mo_392409.count (fun w : Fin 2 => X 0 w = 0) = 2 := by
    rw [hc]
    simp [hX0]
  have c4 : OMA.S_mo_392409.count
      (fun w : Fin 2 => (if w = 0 then (0:ℝ) - 1 else 0 + 1) ≤ -1) = 1 := by
    rw [hc]
    norm_num
  have hZ : Z 0 0 ≠ Z 0 1 := by
    intro heq
    rw [c3, c4, hc] at hA
    by_cases hz : Z 0 1 ≤ -1 <;> simp [hX0, heq, hz] at hA
  have hB : ∀ w, X 1 w = - Z 0 w := by
    intro w
    have e := hstep 0 w
    norm_num [hX0] at e
    linarith
  have hne : X 1 1 ≠ X 1 0 := by
    rw [hB, hB]
    intro e
    exact hZ (by linarith)
  have hC : 2 * OMA.S_mo_392409.count (fun w : Fin 2 => X 1 w = X 1 0 ∧ Z 1 w ≤ X 1 0) =
      OMA.S_mo_392409.count (fun w : Fin 2 => X 1 w = X 1 0) *
      OMA.S_mo_392409.count
        (fun w : Fin 2 => (if w = 0 then X 1 0 - 1 else X 1 0 + 1) ≤ X 1 0) :=
    hcount 1 (X 1 0) (X 1 0)
  have c1 : OMA.S_mo_392409.count (fun w : Fin 2 => X 1 w = X 1 0) = 1 := by
    rw [hc]
    simp [hne]
  have c2 : OMA.S_mo_392409.count
      (fun w : Fin 2 => (if w = 0 then X 1 0 - 1 else X 1 0 + 1) ≤ X 1 0) = 1 := by
    rw [hc]
    norm_num
  rw [c1, c2] at hC
  omega
