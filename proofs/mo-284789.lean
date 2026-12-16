import OMAStatements.S_mo_284789
import Mathlib

/-!
Double the second coordinate to identify the two rectangles.
The square has two tilings, while three distinct tilings suffice on the larger board.
-/

open OMA.S_mo_284789 in
theorem OMA.solution : type_of% @OMA.S_mo_284789.main := by
  refine ⟨1, 1, 1, 2, by decide, by decide, by decide, by decide, ?_, ?_⟩
  · have e : Set.Icc (0 : ℝ) ((2 * 1 : ℕ) : ℝ) ≃ₜ
        Set.Icc (0 : ℝ) ((2 * 2 : ℕ) : ℝ) :=
      { toFun := fun x => ⟨2 * x.val, by
          have h := Set.mem_Icc.mp x.property
          norm_num [Set.mem_Icc] at h ⊢
          constructor <;> linarith⟩
        invFun := fun x => ⟨x.val / 2, by
          have h := Set.mem_Icc.mp x.property
          norm_num [Set.mem_Icc] at h ⊢
          constructor <;> linarith⟩
        left_inv := fun x => Subtype.ext (show 2 * x.val / 2 = x.val by ring)
        right_inv := fun x => Subtype.ext (show 2 * (x.val / 2) = x.val by ring)
        continuous_toFun := by fun_prop
        continuous_invFun := by fun_prop }
    exact ⟨(Homeomorph.refl _).prodCongr e⟩
  · change dimerCount 2 2 ≠ dimerCount 2 4
    have small : dimerCount 2 2 = 2 := by decide +kernel
    let h (j : ℕ) : Finset (ℕ × ℕ) := {(0,j), (1,j)}
    let v (i j : ℕ) : Finset (ℕ × ℕ) := {(i,j), (i,j+1)}
    let s : Finset (Finset (Finset (ℕ × ℕ))) :=
      {{h 0, h 1, h 2, h 3}, {v 0 0, v 1 0, h 2, h 3}, {h 0, h 1, v 0 2, v 1 2}}
    have hs : s.card = 3 := by decide +kernel
    rw [small]
    apply ne_of_lt
    apply lt_of_lt_of_le (show 2 < s.card by omega)
    unfold dimerCount
    apply Finset.card_le_card
    intro t ht
    simp only [s, Finset.mem_insert, Finset.mem_singleton] at ht
    rw [Finset.mem_filter, Finset.mem_powerset]
    rcases ht with rfl | rfl | rfl <;> decide +kernel
