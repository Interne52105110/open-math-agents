import OMAStatements.S_mo_225395
import Mathlib

/-!
The statement is false because `tailRowsDistinct T k α` can never hold for `m ≥ 1`: for
`β = 1 / (2 m)` we have `0 < β < α` (here `α = 1 / 2`, `m ≥ 8`) and `⌊β m⌋₊ = 0`, so the two row
selections are empty functions; they are strictly monotone and satisfy the index conditions
vacuously, and the statement `∀ i j, k ≤ j → T (g i) j = T (h i) j` holds vacuously, while
`tailRowsDistinct` demands its negation.
-/

open OMA.S_mo_225395 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_225395.main) := by
  intro h
  obtain ⟨N, hN⟩ := h (1 / 2) (1 / 2) ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩
  obtain ⟨m, hNm, h8, hev⟩ : ∃ m : ℕ, N ≤ m ∧ 8 ≤ m ∧ Even m :=
    ⟨2 * (N + 8), by omega, by omega, ⟨N + 8, by omega⟩⟩
  obtain ⟨T, -, -, hlet⟩ := hN m hNm h8 hev
  dsimp only at hlet
  obtain ⟨-, hd⟩ := hlet
  have hm : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  have hm8 : (8 : ℝ) ≤ (m : ℝ) := by exact_mod_cast h8
  have hβ0 : (0 : ℝ) < 1 / (2 * (m : ℝ)) := by positivity
  have hβα : 1 / (2 * (m : ℝ)) < 1 / 2 :=
    one_div_lt_one_div_of_lt (by norm_num) (by linarith)
  have hz : ⌊1 / (2 * (m : ℝ)) * (m : ℝ)⌋₊ = 0 := by
    rw [Nat.floor_eq_zero]
    have e : 1 / (2 * (m : ℝ)) * (m : ℝ) = 1 / 2 := by field_simp
    rw [e]
    norm_num
  have h3 := hd (1 / (2 * (m : ℝ))) hβ0 hβα
  rw [hz] at h3
  exact (h3 Fin.elim0 Fin.elim0 (fun a => a.elim0) (fun a => a.elim0) (fun i => i.elim0)
    (fun i => i.elim0)).1 (fun i => i.elim0)
