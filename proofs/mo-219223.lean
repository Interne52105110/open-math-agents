import OMAStatements.S_mo_219223
import Mathlib

/-!
The inclusion holds since `0 < ε`. It is strict: the point `![0, ε]` has distance exactly `ε`
between its two coordinates, so it lies in `config 0` but not in `config ε`.
-/

theorem OMA.solution : type_of% @OMA.S_mo_219223.main := by
  intro ε hε
  refine ⟨fun x hx i j hij => lt_trans hε (hx i j hij), fun h => ?_⟩
  have hd : dist (0 : ℝ) ε = ε := by
    rw [Real.dist_eq, zero_sub, abs_neg, abs_of_pos hε]
  have hx : (![0, ε] : Fin 2 → ℝ) ∈ OMA.S_mo_219223.config 0 := by
    intro i j hij
    fin_cases i <;> fin_cases j
    · exact absurd rfl hij
    · change (0 : ℝ) < dist (0 : ℝ) ε
      rw [hd]
      exact hε
    · change (0 : ℝ) < dist ε (0 : ℝ)
      rw [dist_comm, hd]
      exact hε
    · exact absurd rfl hij
  have h2 := h hx 0 1 (by decide)
  change ε < dist (0 : ℝ) ε at h2
  rw [hd] at h2
  exact lt_irrefl _ h2
