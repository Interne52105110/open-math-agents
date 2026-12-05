import OMAStatements.S_mo_108364
import Mathlib

/-!
Induction on the list of steps: each step changes the coordinate sum by 1 or -1, which flips its
parity, as does adding one to the length.
-/

theorem OMA.solution : type_of% @OMA.S_mo_108364.main := by
  intro steps
  induction steps with
  | nil => intro _; simp
  | cons v l ih =>
    intro h
    have hs := ih (fun w hw => h w (by simp [hw]))
    have hv : v.1 + v.2 = 1 ∨ v.1 + v.2 = -1 := by
      rcases h v (by simp) with rfl | rfl | rfl | rfl <;> simp
    rw [List.map_cons, List.sum_cons, List.length_cons]
    omega
