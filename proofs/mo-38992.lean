import OMAStatements.S_mo_38992
import Mathlib

/-!
The parametric families reduce to `total (fork a) = 1` (a computation of fractions) and the
additivity of `total` over list append. The finitely many exceptional cases (E, F, G) are closed
computations, checked by the kernel.
-/

theorem OMA.solution : type_of% @OMA.S_mo_38992.main := by
  have htot_app : ∀ l₁ l₂ : List (ℕ × ℕ), OMA.S_mo_38992.total (l₁ ++ l₂) =
      OMA.S_mo_38992.total l₁ + OMA.S_mo_38992.total l₂ := by
    intro l₁ l₂
    simp [OMA.S_mo_38992.total]
  have hfork : ∀ a : ℕ, OMA.S_mo_38992.total (OMA.S_mo_38992.fork a) = 1 := by
    intro a
    rcases Nat.eq_zero_or_pos a with rfl | ha
    · decide +kernel
    · rw [OMA.S_mo_38992.fork, if_neg ha.ne', OMA.S_mo_38992.total]
      have h2 : a + 2 - 1 = a + 1 := by omega
      rw [h2]
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
      push_cast
      rw [div_eq_one_iff_eq (by positivity)]
      ring
  have hE : ∀ (t arm : Fin 3) (pos : Fin 6),
      (pos.val < (OMA.S_mo_38992.arms t)[arm.val]! ∧
        1 < (OMA.S_mo_38992.armLabels (OMA.S_mo_38992.centre t)
          ((OMA.S_mo_38992.arms t)[arm.val]!))[pos.val]!) →
      OMA.S_mo_38992.total (OMA.S_mo_38992.parts (.Earm t arm pos)) =
        ((OMA.S_mo_38992.selectedLabel (.Earm t arm pos) : ℕ) : ℚ) := by
    decide +kernel
  have hC : ∀ t : Fin 3, OMA.S_mo_38992.total (OMA.S_mo_38992.parts (.Ecentre t)) =
      ((OMA.S_mo_38992.selectedLabel (.Ecentre t) : ℕ) : ℚ) := by
    decide +kernel
  have hF : ∀ p : Fin 4, OMA.S_mo_38992.total (OMA.S_mo_38992.parts (.F p)) =
      ((OMA.S_mo_38992.selectedLabel (.F p) : ℕ) : ℚ) := by
    decide +kernel
  have hG : ∀ p : Fin 2, OMA.S_mo_38992.total (OMA.S_mo_38992.parts (.G p)) =
      ((OMA.S_mo_38992.selectedLabel (.G p) : ℕ) : ℚ) := by
    decide +kernel
  intro x hx
  rcases x with ⟨a, b⟩ | ⟨a⟩ | ⟨a, b⟩ | ⟨a, b⟩ | ⟨t⟩ | ⟨t, arm, pos⟩ | ⟨pos⟩ | ⟨pos⟩
  · simp only [OMA.S_mo_38992.parts, OMA.S_mo_38992.selectedLabel]
    rw [htot_app, hfork]
    have hb : ((2 * (b + 1) : ℕ) : ℚ) ≠ 0 := by positivity
    simp only [OMA.S_mo_38992.total, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      add_zero, div_self hb]
    norm_num
  · simp only [OMA.S_mo_38992.parts, OMA.S_mo_38992.selectedLabel]
    rw [hfork]
    norm_num
  · simp only [OMA.S_mo_38992.parts, OMA.S_mo_38992.selectedLabel, OMA.S_mo_38992.total,
      List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
    push_cast
    have h1 : (2 * ((a : ℚ) + 1)) ≠ 0 := by positivity
    have h2 : (2 * ((b : ℚ) + 1)) ≠ 0 := by positivity
    rw [div_add_div _ _ h1 h2, div_eq_iff (mul_ne_zero h1 h2)]
    ring
  · simp only [OMA.S_mo_38992.parts, OMA.S_mo_38992.selectedLabel]
    rw [htot_app, hfork, hfork]
    norm_num
  · exact hC t
  · exact hE t arm pos hx
  · exact hF pos
  · exact hG pos
