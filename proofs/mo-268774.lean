import OMAStatements.S_mo_268774
import Mathlib

/-!
The statement is false. Take `n = k = 3` and `f h s = 1` if `h = s`, else `0`. For a constant
threshold `e < 2`, the left side is at most `3 * 3 = 9` while the right side counts at least the
six off-diagonal pairs, giving at least `12`; for `e ≥ 2` the left side is `0`. With
`r h s = 1/10` when `h = s + 1` and `3` otherwise, the left side is `9` and the right side `6`.
-/

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_268774.main) := by
  intro h
  have L : ∀ (g r : Fin 3 → Fin 3 → ℚ), OMA.S_mo_268774.lhs g r ≤ 9 := by
    intro g r
    unfold OMA.S_mo_268774.lhs
    calc _ ≤ 3 * 3 :=
          Nat.mul_le_mul_left 3 (le_trans (Finset.card_filter_le _ _) (le_of_eq (Finset.card_fin 3)))
      _ = 9 := rfl
  have hc : ∀ a b : Fin 3, a ≠ b →
      (1 : ℚ) ≤ |(if a = b then (1 : ℚ) else 0) - (if a = a then 1 else 0)| := by
    decide +kernel
  have hb : ∀ a b : Fin 3,
      |OMA.S_mo_268774.mean (fun s : Fin 3 => if a = s then (1 : ℚ) else 0)
        - (if a = b then 1 else 0)| ≤ 1 := by
    decide +kernel
  have h6 : (Finset.univ.filter fun p : Fin 3 × Fin 3 => p.1 ≠ p.2).card = 6 := by decide
  have key := h 3 3 (by norm_num) (by norm_num) (fun a b => if a = b then (1 : ℚ) else 0)
    (by decide +kernel) ?_ (fun a b => if a = b + 1 then 1 / 10 else 3) (by decide +kernel)
  · exact absurd key (by decide +kernel)
  · intro e he
    by_cases h2 : e < 2
    · refine le_trans (L _ _) ?_
      unfold OMA.S_mo_268774.rhs
      refine le_trans ?_ (Nat.mul_le_mul_left 2
        (Finset.card_le_card (s := Finset.univ.filter fun p : Fin 3 × Fin 3 => p.1 ≠ p.2) ?_))
      · omega
      · intro p hp
        refine Finset.mem_filter.2 ⟨Finset.mem_univ _, p.1, ?_⟩
        exact lt_of_lt_of_le (by linarith : e / 2 < 1) (hc p.1 p.2 (Finset.mem_filter.1 hp).2)
    · rw [not_lt] at h2
      unfold OMA.S_mo_268774.lhs
      rw [Finset.filter_false_of_mem]
      · simp
      · intro s _ hs
        obtain ⟨a, ha⟩ := hs
        exact absurd (lt_of_lt_of_le ha (hb a s)) (not_lt.2 (by linarith))
