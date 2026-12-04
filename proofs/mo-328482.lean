import OMAStatements.S_mo_328482
import Mathlib

/-!
A function that is `K`-Lipschitz satisfies `f z ≤ f 0 + K ‖z‖`, while supercoercivity with rate
`K + 1` gives `(K + 1) ‖z‖ ≤ f z` for `‖z‖` large; so `‖z‖ ≤ f 0` for all large `z`, which is
impossible as soon as `X` has a nonzero vector (scale it to norm `|R| + |f 0| + 1`). Hence `X` is a
subsingleton, and every map on a subsingleton is Lipschitz with constant `0`.
-/

theorem OMA.solution : type_of% @OMA.S_mo_328482.main := by
  intro X _ _ _ f g m hK hsup _ _ _ _ _
  obtain ⟨K, hK⟩ := hK
  have hsub : Subsingleton X := by
    by_contra hns
    obtain ⟨x₁, x₂, h12⟩ := (not_subsingleton_iff_nontrivial.mp hns).exists_pair_ne
    obtain ⟨R, hR⟩ := hsup ((K : ℝ) + 1)
    have hxpos : 0 < ‖x₁ - x₂‖ := norm_pos_iff.mpr (sub_ne_zero.mpr h12)
    have htpos : 0 < |R| + |f 0| + 1 := by positivity
    obtain ⟨z, hz⟩ : ∃ z : X × X, ‖z‖ = |R| + |f 0| + 1 :=
      ⟨(((|R| + |f 0| + 1) / ‖x₁ - x₂‖) • (x₁ - x₂), 0), by
        rw [Prod.norm_mk, norm_smul, norm_zero, Real.norm_eq_abs,
          abs_of_pos (div_pos htpos hxpos), div_mul_cancel₀ _ hxpos.ne', max_eq_left htpos.le]⟩
    have h1 := hR z (by rw [hz]; linarith [le_abs_self R, abs_nonneg (f 0)])
    have h2 := hK.dist_le_mul z 0
    rw [dist_zero_right, hz, Real.dist_eq] at h2
    rw [hz] at h1
    linarith [le_abs_self (f z - f 0), le_abs_self (f 0), abs_nonneg R]
  refine ⟨hsub, 0, LipschitzWith.of_dist_le_mul fun a b => ?_⟩
  rw [Subsingleton.elim a b, dist_self]
  exact mul_nonneg (NNReal.coe_nonneg 0) dist_nonneg
