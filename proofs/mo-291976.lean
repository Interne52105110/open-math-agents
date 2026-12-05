import OMAStatements.S_mo_291976
import Mathlib

/-!
This is Egorov's theorem, available in Mathlib as
`MeasureTheory.tendstoUniformlyOn_of_ae_tendsto`, applied to Lebesgue measure.
-/

theorem OMA.solution : type_of% @OMA.S_mo_291976.main := by
  intro f g s ε hf hg hsm hs hfg hε
  exact MeasureTheory.tendstoUniformlyOn_of_ae_tendsto hf hg hsm hs hfg hε
