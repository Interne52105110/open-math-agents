import OMAStatements.S_mo_389425
import Mathlib

/-! The statement fails for the Kronecker delta: a decomposition with `n` terms would write the
identity matrix of size `n + 1` as a product through `n` columns, so its rank would be at most `n`. -/

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_389425.main) := by
  intro h
  obtain ⟨n, f, g, hfg⟩ := h (fun p => if p.1 = p.2 then 1 else 0)
  obtain ⟨A, hA⟩ : ∃ A : Matrix (Fin (n + 1)) (Fin n) ℝ, ∀ i k, A i k = f k i :=
    ⟨fun i k => f k i, fun _ _ => rfl⟩
  obtain ⟨B, hB⟩ : ∃ B : Matrix (Fin n) (Fin (n + 1)) ℝ, ∀ k j, B k j = g k j :=
    ⟨fun k j => g k j, fun _ _ => rfl⟩
  have key : ∀ i j : Fin (n + 1), (if i = j then (1 : ℝ) else 0) = ∑ k, A i k * B k j := by
    intro i j
    have hij : (if (i : ℕ) = (j : ℕ) then (1 : ℝ) else 0) = ∑ k, f k i * g k j := hfg i j
    simp only [hA, hB]
    rw [← hij]
    by_cases hc : i = j
    · rw [if_pos hc, if_pos (congrArg Fin.val hc)]
    · rw [if_neg hc, if_neg (fun h' => hc (Fin.ext h'))]
  have hmat : (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) = A * B := by
    ext i j
    rw [Matrix.mul_apply, Matrix.one_apply]
    exact key i j
  have hr := Matrix.rank_mul_le_left A B
  rw [← hmat, Matrix.rank_one, Fintype.card_fin] at hr
  have hw := Matrix.rank_le_width A
  omega
