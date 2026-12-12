import OMAStatements.S_mo_352571
import Mathlib

/-!
Transfinite induction on `α` following `Ordinal.limitRecOn`. At `0` the target is `⊤`.
At a successor, `φ` commutes with multiplication by `r`, so the image of `r • S` is `r • φ(S)`.
At a limit, the image of an intersection lies in the intersection of the images.
-/

theorem OMA.solution : type_of% @OMA.S_mo_352571.main := by
  intro R M N _ _ _ _ _ r φ α
  induction α using Ordinal.limitRecOn with
  | zero =>
    simp only [OMA.S_mo_352571.divFiltration, Ordinal.limitRecOn_zero]
    exact le_top
  | add_one o ih =>
    simp only [OMA.S_mo_352571.divFiltration, Ordinal.limitRecOn_add_one] at ih ⊢
    have hc : φ.comp (OMA.S_mo_352571.mulBy R M r) = (OMA.S_mo_352571.mulBy R N r).comp φ :=
      LinearMap.ext fun m => φ.map_smul r m
    rw [← Submodule.map_comp, hc, Submodule.map_comp]
    exact Submodule.map_mono ih
  | limit o ho ih =>
    simp only [OMA.S_mo_352571.divFiltration] at ih ⊢
    rw [Ordinal.limitRecOn_limit _ _ _ _ ho, Ordinal.limitRecOn_limit _ _ _ _ ho]
    apply le_iInf
    intro b
    exact (Submodule.map_mono (iInf_le _ b)).trans (ih b.1 b.2)
