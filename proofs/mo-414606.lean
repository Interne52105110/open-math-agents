import OMAStatements.S_mo_414606
import Mathlib

/-!
For three runners with row lengths two, one and one, evaluate at two ones.
The product gives twelve while the proposed expansion gives eleven.
-/

open OMA.S_mo_414606 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_414606.main) := by
  intro h
  have e := h [[2], [1], [1]] (by decide) (by decide) 2 (fun _ => 1)
  have p : partitions (degree [[2], [1], [1]]) =
      [[1,1,1,1], [2,1,1], [2,2], [3,1], [4]] := by decide
  rw [p] at e
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at e
  have z : schurValue 2 (fun _ => 1) [1,1,1,1] = 0 := by decide
  have y : schurValue 2 (fun _ => 1) [2,1,1] = 0 := by decide
  rw [z, y, mul_zero, mul_zero] at e
  set_option maxHeartbeats 4000000 in
    have c : ribbonCount [[2], [1], [1]] [2,2] = 0 := by decide +kernel
    have b : ribbonCount [[2], [1], [1]] [3,1] = 2 := by decide +kernel
    have a : ribbonCount [[2], [1], [1]] [4] = 1 := by decide +kernel
    rw [c, b, a] at e
    exact (by decide : ¬ (([schurValue 2 (fun _ => 1) [2], schurValue 2 (fun _ => 1) [1],
      schurValue 2 (fun _ => 1) [1]]).prod =
      0 + (0 + ((↑(0 : ℕ) : ℤ) * schurValue 2 (fun _ => 1) [2,2] +
      ((↑(2 : ℕ) : ℤ) * schurValue 2 (fun _ => 1) [3,1] +
      ((↑(1 : ℕ) : ℤ) * schurValue 2 (fun _ => 1) [4] + 0)))))) e
