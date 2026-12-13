import OMAStatements.S_mo_64565
import Mathlib

/-!
At coordinate x the subgroup jumps from bottom to top at stage x.
The constant one section has no uniform stage.
-/

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_64565.main) := by
  intro h
  let S : ℕ → ℕ → AddSubgroup ℤ := fun i x => if x ≤ i then ⊤ else ⊥
  obtain ⟨i, hi⟩ := h ℕ (fun _ => ℤ) S (by
    intro i j hij x
    by_cases hx : x ≤ i
    · simp [S, hx, hx.trans hij]
    · simp [S, hx]) (fun x _ => ⟨x, by simp [S]⟩) (fun _ => 1)
  simpa [S] using hi (i + 1)
