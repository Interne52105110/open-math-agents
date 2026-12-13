import OMAStatements.S_mo_323306
import Mathlib

/-!
Use the reverse triangle inequality for the upper bounds. Evaluating
at the two centers cancels the base point terms in the lower bound.
-/

open OMA.S_mo_323306 in
theorem OMA.solution : type_of% @OMA.S_mo_323306.main := by
  intro X _ w
  refine ⟨?_, ?_, ?_⟩
  · intro y
    refine ⟨sub_self _, LipschitzWith.of_dist_le_mul ?_⟩
    intro x z
    rw [Real.dist_eq]
    simp only [horofunction, sub_sub_sub_cancel_right, NNReal.coe_one, one_mul]
    exact abs_dist_sub_le x z y
  · intro y z
    let f := fun x => |horofunction w y x - horofunction w z x|
    have ub : ∀ a ∈ Set.range f, a ≤ 2 * dist y z := by
      rintro _ ⟨x, rfl⟩
      have hx := abs_le.mp (abs_dist_sub_le y z x)
      have hw := abs_le.mp (abs_dist_sub_le y z w)
      dsimp [f, horofunction]
      rw [dist_comm x y, dist_comm x z, dist_comm w y, dist_comm w z]
      apply abs_le.mpr
      constructor <;> linarith
    have hb : BddAbove (Set.range f) := ⟨_, ub⟩
    refine ⟨?_, csSup_le ⟨f w, w, rfl⟩ ub⟩
    have h₁ := (neg_le_abs _).trans (le_csSup hb (show f y ∈ Set.range f from ⟨y, rfl⟩))
    have h₂ := (le_abs_self _).trans (le_csSup hb (show f z ∈ Set.range f from ⟨z, rfl⟩))
    change dist y z ≤ sSup (Set.range f)
    change -(dist y y - dist w y - (dist y z - dist w z)) ≤ sSup (Set.range f) at h₁
    change dist z y - dist w y - (dist z z - dist w z) ≤ sSup (Set.range f) at h₂
    rw [dist_self] at h₁
    rw [dist_self, dist_comm z y] at h₂
    linarith
  · intro y z h
    have h₁ := congrFun h y
    have h₂ := congrFun h z
    simp only [horofunction, dist_self, dist_comm z y] at h₁ h₂
    apply dist_eq_zero.mp
    linarith
