import OMAStatements.S_mo_218827
import Mathlib

/-!
Each step contributes ±1 to the coordinate sum and 1 to the length, so by induction
(sum + length) is even. With sum = 0 the length is even.
-/

theorem OMA.solution : type_of% @OMA.S_mo_218827.main := by
  have gen : ∀ steps : List (ℤ × ℤ),
      (∀ v ∈ steps, v = (1,0) ∨ v = (-1,0) ∨ v = (0,1) ∨ v = (0,-1)) →
      (2 : ℤ) ∣ (steps.map (fun v => v.1+v.2)).sum + steps.length := by
    intro steps
    induction steps with
    | nil => intro _; simp
    | cons v t ih =>
      intro h
      have hv := h v List.mem_cons_self
      have ht := ih (fun w hw => h w (List.mem_cons_of_mem _ hw))
      have key : v.1 + v.2 = 1 ∨ v.1 + v.2 = -1 := by
        rcases hv with rfl | rfl | rfl | rfl <;> norm_num
      simp only [List.map_cons, List.sum_cons, List.length_cons]
      omega
  intro steps h hs
  have := gen steps h
  rw [hs] at this
  omega
