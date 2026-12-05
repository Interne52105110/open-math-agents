import OMAStatements.S_mo_403021
import Mathlib

/-!
Combine the countably many a.e. bounds with the a.e. convergence. At such a point the
bound |f n x| ≤ C holds for all n and |f n x| tends to |g x|, so |g x| ≤ C.
-/

theorem OMA.solution : type_of% @OMA.S_mo_403021.main := by
  intro Ω _ μ f g C hf hg
  filter_upwards [MeasureTheory.ae_all_iff.2 hf, hg] with x hx hxg
  exact le_of_tendsto' hxg.abs hx
