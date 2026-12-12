import OMAStatements.S_mo_177326
import Mathlib

/-!
Distinct points have distinct lower cuts in the dense subset.
-/

theorem OMA.solution : type_of% @OMA.S_mo_177326.main := by
  intro L _ D hd
  rw [← Cardinal.mk_set]
  let f : L → Set D := fun x => {d | d.val < x}
  have sep (x y : L) (h : x < y) : f x ≠ f y := by
    obtain ⟨d, hd', hx, hy⟩ := hd x y h
    intro e
    have hm : (⟨d, hd'⟩ : D) ∈ f y := hy
    rw [← e] at hm
    exact (not_lt_of_ge hx.le) hm
  apply Cardinal.mk_le_of_injective (f := f)
  intro x y e
  exact le_antisymm (le_of_not_gt fun h => sep y x h e.symm)
    (le_of_not_gt fun h => sep x y h e)
