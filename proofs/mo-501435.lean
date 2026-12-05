import OMAStatements.S_mo_501435
import Mathlib

/-!
The statement is false. Take n = 1, Ω the whole space, K = 0, u = 1 and v = 0.
For a constant function the subgradient image of any set lies in {0}, a null set,
so μu = μv = 0 and m = volume satisfy every hypothesis, but u ≤ v fails.
-/

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_501435.main) := by
  intro h
  have hsub : ∀ (c : ℝ) (E : Set (OMA.S_mo_501435.Point 1)),
      OMA.S_mo_501435.subgradImage Set.univ (fun _ => c) E ⊆ {0} := by
    intro c E p hp
    obtain ⟨x, -, hx⟩ := hp
    have h1 := hx (x + p) (Set.mem_univ _)
    simp only [add_sub_cancel_left, add_le_iff_nonpos_right] at h1
    have h2 : inner ℝ p p = (0 : ℝ) := le_antisymm h1 real_inner_self_nonneg
    rw [Set.mem_singleton_iff]
    exact inner_self_eq_zero.mp h2
  have hvol : ∀ (c : ℝ) (E : Set (OMA.S_mo_501435.Point 1)),
      (0 : MeasureTheory.Measure (OMA.S_mo_501435.Point 1)) E =
        MeasureTheory.volume (OMA.S_mo_501435.subgradImage Set.univ (fun _ => c) E) := by
    intro c E
    rw [MeasureTheory.Measure.coe_zero, Pi.zero_apply]
    exact (MeasureTheory.measure_mono_null (hsub c E) (MeasureTheory.measure_singleton 0)).symm
  have key := h 1 one_pos Set.univ isOpen_univ 0 (fun _ => 1) (fun _ => 0)
    (convexOn_const 1 convex_univ) (convexOn_const 0 convex_univ)
    continuousOn_const continuousOn_const
    (by simp) 0 0 MeasureTheory.volume inferInstance inferInstance inferInstance
    (fun E _ _ => hvol 1 E) (fun E _ _ => hvol 0 E)
    (MeasureTheory.Measure.AbsolutelyContinuous.zero _)
    (MeasureTheory.Measure.AbsolutelyContinuous.zero _)
    (by rw [MeasureTheory.Measure.restrict_univ])
    (Filter.Eventually.of_forall fun x => by simp) 0 (Set.mem_univ _)
  norm_num at key
