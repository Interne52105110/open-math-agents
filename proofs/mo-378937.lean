import OMAStatements.S_mo_378937
import Mathlib

/-!
Dominate the square by the sum of the two integrable norm powers.
Use the lower exponent below one and the higher exponent above one.
-/

open MeasureTheory in
theorem OMA.solution : type_of% @OMA.S_mo_378937.main := by
  intro α _ μ p q hp hp2 hq f hf hg
  have p0 : 0 < p := by linarith
  have q0 : 0 < q := by linarith
  have u := hf.integrable_norm_rpow (by positivity) ENNReal.ofReal_ne_top
  have v := hg.integrable_norm_rpow (by positivity) ENNReal.ofReal_ne_top
  rw [ENNReal.toReal_ofReal p0.le] at u
  rw [ENNReal.toReal_ofReal q0.le] at v
  apply (memLp_two_iff_integrable_sq hf.1).2
  apply (u.add v).mono' (hf.1.pow 2)
  apply Filter.Eventually.of_forall
  intro x
  change ‖f x ^ 2‖ ≤ ‖f x‖ ^ p + ‖f x‖ ^ q
  rw [norm_pow, ← Real.rpow_two]
  rcases le_total ‖f x‖ 1 with h | h
  · exact le_add_of_le_of_nonneg
      (Real.rpow_le_rpow_of_exponent_ge' (norm_nonneg _) h p0.le hp2.le) (by positivity)
  · exact le_add_of_nonneg_of_le (by positivity) (Real.rpow_le_rpow_of_exponent_le h hq.le)
