import OMAStatements.S_mo_353560
import Mathlib

/-!
Translation preserves Haar measure. Ergodicity would make the continuous second projection constant.
-/

open MeasureTheory in
theorem OMA.solution : type_of% @OMA.S_mo_353560.main := by
  intro α
  let T := AddCircle (1 : ℝ)
  constructor
  · have h := (measurePreserving_add_left (volume : Measure T) α).prod
      (MeasurePreserving.id (volume : Measure T))
    simpa only [Prod.map_def, id_eq, add_comm α] using! h
  · intro h
    obtain ⟨c, hc⟩ := h.toPreErgodic.ae_eq_const_of_ae_eq_comp measurable_snd rfl
    have e := Measure.eq_of_ae_eq hc continuous_snd continuous_const
    have hz : (0 : T) = c := congrFun e (0, 0)
    have he : ((1 / 2 : ℝ) : AddCircle (1 : ℝ)) = 0 :=
      (show ((1 / 2 : ℝ) : AddCircle (1 : ℝ)) = c from congrFun e (0, ↑(1 / 2 : ℝ))).trans hz.symm
    rw [AddCircle.coe_eq_zero_iff_of_mem_Ico (p := (1 : ℝ)) (a := 1 / 2) (by constructor <;> norm_num)] at he
    norm_num at he
