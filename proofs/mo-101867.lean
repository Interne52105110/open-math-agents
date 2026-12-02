import OMAStatements.S_mo_101867
import Mathlib

/-!
Key inequality: `(∫ L b)^2 ≤ ∫ (L b)^2` for every `b`, since the variance is nonnegative.
A minimiser `a` of the mean has `L a = c` a.e., so its mean is `c ≥ 0` and its second moment is
`c^2`; then `c^2 ≤ (∫ L b)^2 ≤ ∫ (L b)^2`. Conversely, if `a` minimises the second moment, compare
with a minimiser `a₀` of the mean (constant `c`): `(∫ L a)^2 ≤ c^2`, so `∫ L a ≤ c ≤ ∫ L b`.
-/

open MeasureTheory ProbabilityTheory in
theorem OMA.solution : type_of% @OMA.S_mo_101867.main := by
  intro X A _ μ _ L hint hint2 hnn hex hconst a
  have hJ : ∀ b, (∫ x, L b x ∂μ) ^ 2 ≤ ∫ x, L b x ^ 2 ∂μ := by
    intro b
    have hm : MemLp (L b) 2 μ :=
      (memLp_two_iff_integrable_sq (hint b).aestronglyMeasurable).mpr (hint2 b)
    have h0 := variance_nonneg (L b) μ
    rw [variance_eq_sub hm] at h0
    have h1 : 0 ≤ (∫ x, L b x ^ 2 ∂μ) - (∫ x, L b x ∂μ) ^ 2 := h0
    linarith
  have hpos : ∀ b, 0 ≤ ∫ x, L b x ∂μ := fun b => integral_nonneg_of_ae (hnn b)
  have hval : ∀ a', (∀ b, (∫ x, L a' x ∂μ) ≤ ∫ x, L b x ∂μ) →
      ∃ c : ℝ, (∫ x, L a' x ∂μ) = c ∧ (∫ x, L a' x ^ 2 ∂μ) = c ^ 2 := by
    intro a' h
    obtain ⟨c, hc⟩ := hconst a' h
    refine ⟨c, ?_, ?_⟩
    · calc (∫ x, L a' x ∂μ) = ∫ _x, c ∂μ := integral_congr_ae hc
        _ = c := by simp
    · calc (∫ x, L a' x ^ 2 ∂μ) = ∫ _x, c ^ 2 ∂μ :=
            integral_congr_ae (hc.mono fun x hx => by simp [hx])
        _ = c ^ 2 := by simp
  constructor
  · intro ha b
    obtain ⟨c, e1, e2⟩ := hval a ha
    have hcm : c ≤ ∫ x, L b x ∂μ := by rw [← e1]; exact ha b
    have hc0 : 0 ≤ c := by rw [← e1]; exact hpos a
    calc (∫ x, L a x ^ 2 ∂μ) = c ^ 2 := e2
      _ ≤ (∫ x, L b x ∂μ) ^ 2 := pow_le_pow_left₀ hc0 hcm 2
      _ ≤ _ := hJ b
  · intro ha b
    obtain ⟨a0, ha0⟩ := hex
    obtain ⟨c, e1, e2⟩ := hval a0 ha0
    have h1 := hJ a
    have h2 := ha a0
    rw [e2] at h2
    have hc0 : 0 ≤ c := by rw [← e1]; exact hpos a0
    have hm0 := hpos a
    have hle : (∫ x, L a x ∂μ) ≤ c := by nlinarith
    calc (∫ x, L a x ∂μ) ≤ c := hle
      _ = ∫ x, L a0 x ∂μ := e1.symm
      _ ≤ _ := ha0 b
