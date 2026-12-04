import OMAStatements.S_mo_34936
import Mathlib

/-!
A word of degree at least `2` is a bracket, so its value is a commutator and has trace `0`.
Hence every sum of such values has trace `0`, while the identity matrix of size `n > 0` has
trace `n ≠ 0` in characteristic zero.
-/

theorem OMA.solution : type_of% @OMA.S_mo_34936.main := by
  intro K _ _ d
  rintro ⟨n, hn, h⟩
  have key : ∀ (k : ℕ) (w : OMA.S_mo_34936.Word K n k), 2 ≤ k → Matrix.trace w.value = 0 := by
    intro k w hk
    cases w with
    | leaf A => omega
    | bracket u v =>
      show Matrix.trace (u.value * v.value - v.value * u.value) = 0
      rw [Matrix.trace_sub, Matrix.trace_mul_comm, sub_self]
  have hall : ∀ l : List (Σ k : ℕ, OMA.S_mo_34936.Word K n k),
      (∀ w ∈ l, 2 ≤ w.1 ∧ w.1 ≤ d) → Matrix.trace (l.map (fun w => w.2.value)).sum = 0 := by
    intro l
    induction l with
    | nil =>
      intro _
      simp
    | cons w t ih =>
      intro hw
      rw [List.map_cons, List.sum_cons, Matrix.trace_add,
        key w.1 w.2 (hw w List.mem_cons_self).1,
        ih (fun x hx => hw x (List.mem_cons_of_mem _ hx)), add_zero]
  obtain ⟨l, hl, hsum⟩ := h 1
  have h0 := hall l hl
  rw [hsum, Matrix.trace_one, Fintype.card_fin] at h0
  exact hn.ne' (Nat.cast_eq_zero.mp h0)
