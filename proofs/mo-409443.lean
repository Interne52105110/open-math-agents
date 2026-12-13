import OMAStatements.S_mo_409443
import Mathlib

/-!
Complete a square in the integrand to bound the loss on the outer intervals.
On the inner interval the cutoff is constant. Add the three estimates.
-/

open Set intervalIntegral in
theorem OMA.solution : type_of% @OMA.S_mo_409443.main := by
  intro r R l L a c u v e d hr hR hl hL hb he hd ca cc cu cv ce cd hz
  let F (x : ℝ) := a x * v x * (2 * e x * d x * u x + e x ^ 2 * v x) +
    c x * u x * (e x ^ 2 * u x)
  let K := 4 * L ^ 2 / (l ^ 2 * (R - r) ^ 2)
  change (∫ x in (-R)..R, F x) = 0 at hz
  have cf : ContinuousOn F (Icc (-R) R) := by
    unfold F
    fun_prop
  have outer (p q : ℝ) (hp : -R ≤ p) (hpq : p ≤ q) (hq : q ≤ R) :
      -(l * K) * (∫ x in p..q, u x ^ 2) ≤ ∫ x in p..q, F x := by
    have hs := Icc_subset_Icc hp hq
    rw [← integral_const_mul]
    apply integral_mono_on hpq _ ((cf.mono hs).intervalIntegrable_of_Icc hpq)
    · intro x hx
      obtain ⟨h₁, h₂, h₃⟩ := hb x (hs hx)
      have hd' := hd x (hs hx)
      have hpos : 0 < R - r := sub_pos.mpr hR
      have hh : a x * d x ^ 2 ≤ l * K := by
        calc
          _ ≤ L * (1 / (R - r)) ^ 2 := by
            exact mul_le_mul h₂ (by simpa using pow_le_pow_left₀ (abs_nonneg _) hd' 2)
              (sq_nonneg _) (hl.le.trans hL)
          _ ≤ _ := by
            unfold K
            field_simp
            nlinarith
      unfold F
      linear_combination
        (u x ^ 2) * hh + mul_nonneg (hl.le.trans h₁) (sq_nonneg (e x * v x + d x * u x)) +
        mul_nonneg h₃ (sq_nonneg (e x * u x))
    · exact (continuousOn_const.mul ((cu.mono hs).pow 2)).intervalIntegrable_of_Icc hpq
  have h₁ := neg_le_neg hR.le
  have h₂ : -r ≤ r := by linarith
  have h₃ := hR.le
  have hs := Icc_subset_Icc h₁ h₃
  have mid : l * (∫ x in (-r)..r, v x ^ 2) ≤ ∫ x in (-r)..r, F x := by
    rw [← integral_const_mul]
    apply integral_mono_on h₂
      ((continuousOn_const.mul ((cv.mono hs).pow 2)).intervalIntegrable_of_Icc h₂)
      ((cf.mono hs).intervalIntegrable_of_Icc h₂)
    intro x hx
    obtain ⟨ha, _, hc⟩ := hb x (hs hx)
    change l * v x ^ 2 ≤ F x
    unfold F
    rw [(he x hx).1, (he x hx).2]
    linear_combination (v x ^ 2) * ha + mul_nonneg hc (sq_nonneg (u x))
  rw [← integral_add_adjacent_intervals
    ((cf.mono (Icc_subset_Icc le_rfl h₃)).intervalIntegrable_of_Icc (h₁.trans h₂))
    ((cf.mono (Icc_subset_Icc (h₁.trans h₂) le_rfl)).intervalIntegrable_of_Icc h₃),
    ← integral_add_adjacent_intervals
    ((cf.mono (Icc_subset_Icc le_rfl (h₂.trans h₃))).intervalIntegrable_of_Icc h₁)
    ((cf.mono hs).intervalIntegrable_of_Icc h₂)] at hz
  apply le_of_mul_le_mul_left _ hl
  change _ ≤ l * (K * _)
  linear_combination mid + outer (-R) (-r) le_rfl h₁ (h₂.trans h₃) +
    outer r R (h₁.trans h₂) h₃ le_rfl + hz
