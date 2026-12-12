import OMAStatements.S_mo_263082
import Mathlib

/-!
Enlargement shrinks the feasible set for the energy. Its positive lower
bound permits inversion. For the rational estimate use norm multiplicativity.
-/

open OMA.S_mo_263082 in
theorem OMA.solution : type_of% @OMA.S_mo_263082.main := by
  constructor
  · intro M E s A U V c huv hc hex hl
    obtain ⟨x, y, hx, hy⟩ := hex
    have hs : Vᶜ ⊆ Uᶜ := Set.compl_subset_compl.mpr huv
    have hb : c ≤ condenserEnergy E s A Uᶜ := by
      unfold condenserEnergy
      refine le_csInf ?_ ?_
      · exact ⟨E x y, x, y, hx, hy.trans hs, rfl⟩
      rintro _ ⟨a, b, ha, hb, rfl⟩
      exact hl a b ha hb
    have he : condenserEnergy E s A Uᶜ ≤ condenserEnergy E s A Vᶜ := by
      unfold condenserEnergy
      refine le_csInf ?_ ?_
      · exact ⟨E x y, x, y, hx, hy, rfl⟩
      rintro _ ⟨a, b, ha, hb, rfl⟩
      refine csInf_le ?_ ?_
      · exact ⟨c, by
          rintro _ ⟨u, v, hu, hv, rfl⟩
          exact hl u v hu hv⟩
      exact ⟨a, b, ha, hb.trans hs, rfl⟩
    refine ⟨he, ?_, ?_⟩
    · simpa [one_div, condenserCap] using one_div_le_one_div_of_le (hc.trans_le hb) he
    · simpa [condenserCap, div_eq_mul_inv] using Real.exp_le_exp.mpr (neg_le_neg he)
  · intro n a b f z w A m F d hz hm hw hf hd hdist
    rw [norm_mul, norm_div, norm_div, mul_comm (F / d)]
    exact mul_le_mul (div_le_div₀ ((norm_nonneg _).trans hz) hz hm hw)
      (div_le_div₀ ((norm_nonneg _).trans hf) hf hd hdist)
      (by positivity) (div_nonneg ((norm_nonneg _).trans hz) hm.le)
