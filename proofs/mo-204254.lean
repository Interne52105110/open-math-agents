import OMAStatements.S_mo_204254
import Mathlib

/-!
Restrict a coloring to the smaller graph. For six vertices, absence of
a monochromatic triangle gives incompatible constraints on the fifteen edges.
-/

theorem OMA.solution : type_of% @OMA.S_mo_204254.main := by
  constructor
  · intro V X Y F₁ F₂ G H h hf red hr
    rcases hf (red ⊓ F₁) inf_le_right with ⟨f, hred⟩ | ⟨f, hblue⟩
    · exact Or.inl ⟨f, fun u v huv => (hred u v huv).1⟩
    · right
      refine ⟨f, ?_⟩
      intro u v huv
      obtain ⟨he, hn⟩ := hblue u v huv
      exact ⟨h he, fun e => hn ⟨e, he⟩⟩
  · intro R _
    by_contra h
    have tri (a b c : Fin 6) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
        (R.Adj a b ∨ R.Adj a c ∨ R.Adj b c) ∧
        (¬ R.Adj a b ∨ ¬ R.Adj a c ∨ ¬ R.Adj b c) := by
      let f : Fin 3 ↪ Fin 6 := ⟨![a,b,c], by
        intro i j
        fin_cases i <;> fin_cases j <;>
          simp [hab, hac, hbc, Ne.symm hab, Ne.symm hac, Ne.symm hbc]⟩
      have fa : f 0 = a := rfl
      have fb : f 1 = b := rfl
      have fc : f 2 = c := rfl
      constructor
      · by_contra! hn
        apply h
        right
        refine ⟨f, ?_⟩
        intro u v huv
        refine ⟨f.injective.ne huv, ?_⟩
        intro e
        have hba := mt SimpleGraph.Adj.symm hn.1
        have hca := mt SimpleGraph.Adj.symm hn.2.1
        have hcb := mt SimpleGraph.Adj.symm hn.2.2
        fin_cases u <;> fin_cases v <;> simp [fa, fb, fc, hn.1, hn.2.1, hn.2.2, hba, hca, hcb] at e
      · by_contra! hn
        apply h
        left
        refine ⟨f, ?_⟩
        intro u v huv
        have hne : u ≠ v := huv
        fin_cases u <;> fin_cases v <;>
          simp [fa, fb, fc, hn.1, hn.2.1, hn.2.2, hn.1.symm, hn.2.1.symm, hn.2.2.symm] at hne ⊢
    have h012 := tri 0 1 2 (by decide) (by decide) (by decide)
    have h013 := tri 0 1 3 (by decide) (by decide) (by decide)
    have h014 := tri 0 1 4 (by decide) (by decide) (by decide)
    have h015 := tri 0 1 5 (by decide) (by decide) (by decide)
    have h023 := tri 0 2 3 (by decide) (by decide) (by decide)
    have h024 := tri 0 2 4 (by decide) (by decide) (by decide)
    have h025 := tri 0 2 5 (by decide) (by decide) (by decide)
    have h034 := tri 0 3 4 (by decide) (by decide) (by decide)
    have h035 := tri 0 3 5 (by decide) (by decide) (by decide)
    have h045 := tri 0 4 5 (by decide) (by decide) (by decide)
    have h123 := tri 1 2 3 (by decide) (by decide) (by decide)
    have h124 := tri 1 2 4 (by decide) (by decide) (by decide)
    have h125 := tri 1 2 5 (by decide) (by decide) (by decide)
    have h134 := tri 1 3 4 (by decide) (by decide) (by decide)
    have h135 := tri 1 3 5 (by decide) (by decide) (by decide)
    have h145 := tri 1 4 5 (by decide) (by decide) (by decide)
    have h234 := tri 2 3 4 (by decide) (by decide) (by decide)
    have h235 := tri 2 3 5 (by decide) (by decide) (by decide)
    have h245 := tri 2 4 5 (by decide) (by decide) (by decide)
    have h345 := tri 3 4 5 (by decide) (by decide) (by decide)
    grind only
