import OMAStatements.S_mo_255704
import Mathlib

/-!
Only one half-open interval can contain the evaluation point. Bound its coefficient by the power sum and use the triangle inequality for superpositions.
-/

theorem OMA.solution : type_of% @OMA.S_mo_255704.main := by
  intro H _ _ p hp
  constructor
  · intro n t v ht hv s
    unfold OMA.S_mo_255704.upAtom
    by_cases h : ∃ i : Fin n, s ∈ Set.Ico (t i.castSucc) (t i.succ)
    · obtain ⟨i, hi⟩ := h
      rw [Finset.sum_eq_single i, Set.indicator_of_mem hi]
      · have hb : ‖v i‖ ^ p ≤ 1 :=
          (Finset.single_le_sum (f := fun j => ‖v j‖ ^ p)
            (fun j _ => Real.rpow_nonneg (norm_nonneg _) _) (Finset.mem_univ i)).trans hv
        exact le_of_not_gt fun hgt => (Real.one_lt_rpow hgt (by linarith)).not_ge hb
      · intro j _ hj
        apply Set.indicator_of_notMem
        intro hmem
        rcases lt_or_gt_of_ne hj with hji | hij
        · exact hmem.2.not_ge ((ht.monotone (show j.succ ≤ i.castSucc from hji)).trans hi.1)
        · exact hi.2.not_ge ((ht.monotone (show i.succ ≤ j.castSucc from hij)).trans hmem.1)
      · simp
    · push Not at h
      simp [Set.indicator_of_notMem, h]
  · intro m c a ha s
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
    rw [norm_smul]
    exact mul_le_of_le_one_right (norm_nonneg _) (ha j s)
