import OMAStatements.S_mo_349006
import Mathlib

/-! Compose with `e x`, its inverse, `d x` or `sym x`; the hypothesis `sym ∘ d = e` gives
`e⁻¹ (sym (d v)) = v`. -/

theorem OMA.solution : type_of% @OMA.S_mo_349006.main := by
  intro M Γ J A S F _ _ _ _ _ _ _ _ j sym d e h P
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · rintro ⟨q, hq⟩
    exact ⟨fun x => (q x).comp (e x).symm.toLinearMap, fun u x =>
      (hq u x).trans (congrArg (q x) ((e x).symm_apply_apply (j u x)).symm)⟩
  · rintro ⟨Q, hQ⟩
    exact ⟨fun x => (Q x).comp (e x).toLinearMap, fun u x => hQ u x⟩
  · rintro ⟨q, hq⟩
    exact ⟨fun x => ((q x).comp (e x).symm.toLinearMap).comp (sym x), fun u x =>
      (hq u x).trans (congrArg (q x) (((e x).symm_apply_apply (j u x)).symm.trans
        (congrArg (e x).symm (LinearMap.congr_fun (h x) (j u x)).symm)))⟩
  · rintro ⟨T, hT⟩
    exact ⟨fun x => (T x).comp (d x), fun u x => hT u x⟩
