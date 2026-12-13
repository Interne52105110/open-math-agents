import OMAStatements.S_mo_85591
import Mathlib

/-!
A nonnegative function agrees almost everywhere with the square of its bounded measurable square root. Apply positivity to differences.
-/

open OMA.S_mo_85591 in
theorem OMA.solution : type_of% @OMA.S_mo_85591.main := by
  intro X _ μ ρ h he
  have pos (f : BoundedMeasurable X) (hf : ∀ᵐ x ∂μ, 0 ≤ f.val x) (x : X) :
      0 ≤ (ρ f).val x := by
    obtain ⟨hm, C, hC⟩ := f.property
    let g : BoundedMeasurable X := ⟨fun y => Real.sqrt (f.val y),
      hm.sqrt, Real.sqrt C, fun y => by
        rw [abs_of_nonneg (Real.sqrt_nonneg _)]
        exact Real.sqrt_le_sqrt ((le_abs_self _).trans (hC y))⟩
    have eq : ρ f = ρ (g * g) := by
      apply he
      filter_upwards [hf] with y hy
      exact (Real.mul_self_sqrt hy).symm
    rw [eq, map_mul]
    exact mul_self_nonneg ((ρ g).val x)
  have mono (f g : BoundedMeasurable X) (hfg : ∀ᵐ x ∂μ, f.val x ≤ g.val x) (x : X) :
      (ρ f).val x ≤ (ρ g).val x := by
    have ht := pos (g - f) (hfg.mono fun _ hy => sub_nonneg.mpr hy) x
    rw [map_sub] at ht
    exact sub_nonneg.mp ht
  refine ⟨fun f => he _ _ (h f), pos, mono, ?_⟩
  intro f c hc x
  have ht := mono f (algebraMap ℝ (BoundedMeasurable X) c) hc x
  rw [ρ.commutes] at ht
  exact ht
