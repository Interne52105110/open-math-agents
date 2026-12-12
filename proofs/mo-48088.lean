import OMAStatements.S_mo_48088
import Mathlib

/-!
Take `ν` the pushforward of `μ` by the diagonal map. It is invariant because the diagonal
commutes with `T`; the product is invariant by `map_prod_map`; and `ν (S ×ˢ Sᶜ) = 0` while
`(μ.prod μ) (S ×ˢ Sᶜ) = μ S * (1 - μ S) > 0`.
-/

open MeasureTheory in
theorem OMA.solution : type_of% @OMA.S_mo_48088.main := by
  intro X _ T μ _ hT hμ ⟨S, hS, hS0, hS1⟩
  have hd : Measurable (fun x : X => (x, x)) := measurable_id.prodMk measurable_id
  refine ⟨μ.map (fun x => (x, x)), Measure.isProbabilityMeasure_map hd.aemeasurable, ?_, ?_, ?_⟩
  · rw [Measure.map_map (hT.prodMap hT) hd]
    have hc : (Prod.map T T ∘ fun x : X => (x, x)) = (fun x => (x, x)) ∘ T := rfl
    rw [hc, ← Measure.map_map hd hT, hμ]
  · rw [← Measure.map_prod_map μ μ hT hT, hμ]
  · intro h
    have hm : MeasurableSet (S ×ˢ Sᶜ) := hS.prod hS.compl
    have h1 : (μ.map (fun x => (x, x))) (S ×ˢ Sᶜ) = (μ.prod μ) (S ×ˢ Sᶜ) := by rw [h]
    rw [Measure.map_apply hd hm, Measure.prod_prod] at h1
    have he : (fun x : X => (x, x)) ⁻¹' (S ×ˢ Sᶜ) = ∅ := by
      ext x
      simp
    rw [he, measure_empty, prob_compl_eq_one_sub hS] at h1
    have hpos : 0 < μ S * (1 - μ S) := ENNReal.mul_pos hS0.ne' (tsub_pos_of_lt hS1).ne'
    rw [← h1] at hpos
    exact lt_irrefl 0 hpos
