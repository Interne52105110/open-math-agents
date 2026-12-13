import OMAStatements.S_mo_487684
import Mathlib

/-!
Bound the functional error by the integral of the scalar cutoff error
times the norm. Dominated convergence applies to this measurable product.
-/

open MeasureTheory Filter Topology in
theorem OMA.solution : type_of% @OMA.S_mo_487684.main := by
  intro M E F G _ μ _ _ _ T hT
  constructor
  · intro ω C _ hm hb
    have aux (χ : ℕ → M → ℝ) (hχ : ∀ n, Measurable (χ n))
        (hr : ∀ n x, 0 ≤ χ n x ∧ χ n x ≤ 1)
        (hl : ∀ x, Tendsto (fun n => χ n x) atTop (𝓝 1)) :
        Tendsto (fun n => T (fun x => χ n x • ω x)) atTop (𝓝 (T ω)) := by
      let f (n : ℕ) (x : M) := (1 - χ n x) * ‖ω x‖
      have lim : Tendsto (fun n => ∫ x, f n x ∂μ) atTop (𝓝 (∫ _ : M, (0 : ℝ) ∂μ)) := by
        apply tendsto_integral_of_dominated_convergence (fun _ => C)
        · exact fun n => (measurable_const.sub (hχ n)).aestronglyMeasurable.mul hm
        · exact integrable_const _
        · intro n
          refine Eventually.of_forall fun x => ?_
          obtain ⟨h, k⟩ := hr n x
          rw [Real.norm_eq_abs, abs_of_nonneg (show 0 ≤ f n x from
            mul_nonneg (sub_nonneg.mpr k) (norm_nonneg _))]
          exact (mul_le_of_le_one_left (norm_nonneg _) (sub_le_self 1 h)).trans (hb x)
        · refine Eventually.of_forall fun x => ?_
          simpa [f] using ((tendsto_const_nhds (x := (1 : ℝ))).sub (hl x)).mul_const ‖ω x‖
      rw [integral_zero] at lim
      apply tendsto_iff_norm_sub_tendsto_zero.mpr
      refine squeeze_zero (fun _ => norm_nonneg _) (fun n => ?_) lim
      rw [Real.norm_eq_abs, abs_sub_comm, ← map_sub]
      apply (hT _).trans
      apply le_of_eq
      apply integral_congr_ae
      refine Eventually.of_forall fun x => ?_
      change ‖ω x - χ n x • ω x‖ = f n x
      have he : ω x - χ n x • ω x = (1 - χ n x) • ω x := by rw [sub_smul, one_smul]
      unfold f
      rw [he, norm_smul, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr (hr n x).2)]
    intro χ₁ χ₂ m₁ r₁ l₁ m₂ r₂ l₂
    have t := aux χ₁ m₁ r₁ l₁
    exact ⟨t, by simpa using t.sub (aux χ₂ m₂ r₂ l₂)⟩
  · intro S d p h k
    exact ⟨h, fun η => by rw [k, map_zero]⟩
