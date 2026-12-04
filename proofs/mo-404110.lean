import OMAStatements.S_mo_404110
import Mathlib

/-!
Clearing denominators, `z * a z = -b z⁻¹` and `z^3 f z - 3 z^2 a z + z^2 = g z⁻¹` for `z ≠ 0`.
An entire function `k` with `k z = h z⁻¹` (`h` entire) is bounded, hence constant by Liouville.
So `z * a z = 0`, i.e. `a z = 0` off zero, and `z^3 f z + z^2 = 0` off zero, so the continuous
function `z * f z + 1` vanishes on the dense set `{0}ᶜ`, hence at `0`, giving `1 = 0`.
-/

theorem OMA.solution : type_of% @OMA.S_mo_404110.main := by
  rintro ⟨a, b, f, g, ha, hb, hf, hg, H⟩
  have key : ∀ k h : ℂ → ℂ, Differentiable ℂ k → Differentiable ℂ h →
      (∀ z : ℂ, z ≠ 0 → k z = h z⁻¹) → ∀ z, k z = k 0 := by
    intro k h hk hh hkh
    obtain ⟨C₁, hC₁⟩ := (isCompact_closedBall (0 : ℂ) 1).exists_bound_of_continuousOn
      hk.continuous.continuousOn
    obtain ⟨C₂, hC₂⟩ := (isCompact_closedBall (0 : ℂ) 1).exists_bound_of_continuousOn
      hh.continuous.continuousOn
    have hbd : Bornology.IsBounded (Set.range k) := by
      rw [isBounded_iff_forall_norm_le]
      refine ⟨max C₁ C₂, ?_⟩
      rintro _ ⟨z, rfl⟩
      by_cases hz : ‖z‖ ≤ 1
      · exact (hC₁ z (mem_closedBall_zero_iff.mpr hz)).trans (le_max_left _ _)
      · rw [not_le] at hz
        have hz0 : z ≠ 0 := by
          rintro rfl
          norm_num at hz
        rw [hkh z hz0]
        refine (hC₂ z⁻¹ ?_).trans (le_max_right _ _)
        rw [mem_closedBall_zero_iff, norm_inv]
        exact inv_le_one_of_one_le₀ hz.le
    intro z
    exact hk.apply_eq_apply_of_bounded hbd z 0
  have h1 : ∀ z : ℂ, z ≠ 0 → (fun z => z * a z) z = (fun w => -b w) z⁻¹ := by
    intro z hz
    show z * a z = -b z⁻¹
    have e := (H z hz).1
    have c3 : z ^ 3 * (z ^ 3)⁻¹ = 1 := mul_inv_cancel₀ (pow_ne_zero 3 hz)
    have c2 : z ^ 2 * (z ^ 2)⁻¹ = 1 := mul_inv_cancel₀ (pow_ne_zero 2 hz)
    linear_combination z ^ 3 * e - b z⁻¹ * c3 - z * a z * c2
  have h2 : ∀ z : ℂ, z ≠ 0 →
      (fun z => z ^ 3 * f z - 3 * z ^ 2 * a z + z ^ 2) z = g z⁻¹ := by
    intro z hz
    show z ^ 3 * f z - 3 * z ^ 2 * a z + z ^ 2 = g z⁻¹
    have e := (H z hz).2
    have c3 : z ^ 3 * (z ^ 3)⁻¹ = 1 := mul_inv_cancel₀ (pow_ne_zero 3 hz)
    have c4 : z ^ 4 * (z ^ 4)⁻¹ = 1 := mul_inv_cancel₀ (pow_ne_zero 4 hz)
    have c6 : z ^ 6 * (z ^ 6)⁻¹ = 1 := mul_inv_cancel₀ (pow_ne_zero 6 hz)
    linear_combination -z ^ 6 * e - z ^ 3 * f z * c3 + 3 * z ^ 2 * a z * c4 - z ^ 2 * c4
      + g z⁻¹ * c6
  have ha0 : ∀ z : ℂ, z ≠ 0 → a z = 0 := by
    intro z hz
    have hA : z * a z = 0 * a 0 :=
      key (fun z => z * a z) (fun w => -b w) (by fun_prop) (by fun_prop) h1 z
    rw [zero_mul] at hA
    exact (mul_eq_zero.mp hA).resolve_left hz
  have hm : ∀ z : ℂ, z ≠ 0 → z * f z + 1 = 0 := by
    intro z hz
    have hK : z ^ 3 * f z - 3 * z ^ 2 * a z + z ^ 2 =
        0 ^ 3 * f 0 - 3 * 0 ^ 2 * a 0 + 0 ^ 2 :=
      key (fun z => z ^ 3 * f z - 3 * z ^ 2 * a z + z ^ 2) g (by fun_prop) hg h2 z
    have haz := ha0 z hz
    have hz2 : z ^ 2 * (z * f z + 1) = 0 := by
      linear_combination hK + 3 * z ^ 2 * haz
    exact (mul_eq_zero.mp hz2).resolve_left (pow_ne_zero 2 hz)
  have hcl : IsClosed {z : ℂ | z * f z + 1 = 0} :=
    isClosed_eq ((continuous_id.mul hf.continuous).add continuous_const) continuous_const
  have hsub : ({0}ᶜ : Set ℂ) ⊆ {z : ℂ | z * f z + 1 = 0} := fun z hz => hm z hz
  have h0 : (0 : ℂ) ∈ {z : ℂ | z * f z + 1 = 0} := by
    apply closure_minimal hsub hcl
    rw [(dense_compl_singleton (0 : ℂ)).closure_eq]
    trivial
  have h0' : (0 : ℂ) * f 0 + 1 = 0 := h0
  simp at h0'
