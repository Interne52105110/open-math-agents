import OMAStatements.S_mo_32213
import Mathlib

/-!
Work with almost everywhere representatives of the products.
Orthogonal projection contracts norms and fixes the subspace.
Move both projections across the inner product before integrating.
-/

open MeasureTheory Filter in
open OMA.S_mo_32213 in
theorem OMA.solution : type_of% @OMA.S_mo_32213.main := by
  intro X _ μ H _
  have ae (g : X → ℂ) (hg : Measurable g) (M : ℝ) (hM : 0 ≤ M)
      (hb : ∀ x, ‖g x‖ ≤ M) (f : Lp ℂ 2 μ) :
      ∀ᵐ x ∂μ, mulL2 g hg M hM hb f x = g x * f x := by
    unfold mulL2
    exact MemLp.coeFn_toLp _
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro g hg M hM hb f
    change ‖H.starProjection (mulL2 g hg M hM hb f.val)‖ ≤ M * ‖f.val‖
    refine (H.norm_starProjection_apply_le _).trans (Lp.norm_le_mul_norm_of_ae_le_mul ?_)
    filter_upwards [ae g hg M hM hb f.val] with x hx
    rw [hx, norm_mul]
    exact mul_le_mul_of_nonneg_right (hb x) (norm_nonneg _)
  · intro f
    apply Subtype.ext
    have e : mulL2 (fun _ => 1) measurable_const 1 zero_le_one (fun _ => by simp) f.val =
        f.val := by
      apply Lp.ext
      filter_upwards [ae (fun _ => 1) measurable_const 1 zero_le_one (fun _ => by simp) f.val]
        with x hx
      rw [hx, one_mul]
    exact (congrArg H.starProjection e).trans (H.starProjection_mem_subspace_eq_self f)
  · intro g k hg hk M N hM hN hb hc f
    have bd := fun x => (norm_add_le (g x) (k x)).trans (add_le_add (hb x) (hc x))
    have e : mulL2 (fun x => g x + k x) (hg.add hk) (M+N) (add_nonneg hM hN) bd f.val =
        mulL2 g hg M hM hb f.val + mulL2 k hk N hN hc f.val := by
      apply Lp.ext
      filter_upwards [ae (fun x => g x + k x) (hg.add hk) _ (add_nonneg hM hN) bd f.val,
        ae g hg M hM hb f.val, ae k hk N hN hc f.val,
        Lp.coeFn_add (mulL2 g hg M hM hb f.val) (mulL2 k hk N hN hc f.val)] with x h h₁ h₂ h₃
      rw [h, h₃, Pi.add_apply, h₁, h₂, add_mul]
    apply Subtype.ext
    exact (congrArg H.starProjection e).trans (map_add H.starProjection _ _)
  · intro g hg M hM hb f k
    let c := fun x => starRingEnd ℂ (g x)
    have hc : Measurable c := Complex.continuous_conj.measurable.comp hg
    have bd : ∀ x, ‖c x‖ ≤ M := fun x => by simpa [c] using hb x
    change inner ℂ (H.starProjection (mulL2 g hg M hM hb f.val)) k.val =
      inner ℂ f.val (H.starProjection (mulL2 c hc M hM bd k.val))
    rw [H.inner_starProjection_left_eq_right, H.starProjection_mem_subspace_eq_self,
      ← H.inner_starProjection_left_eq_right f.val, H.starProjection_mem_subspace_eq_self,
      L2.inner_def, L2.inner_def]
    apply integral_congr_ae
    filter_upwards [ae g hg M hM hb f.val, ae c hc M hM bd k.val] with x h₁ h₂
    rw [h₁, h₂]
    change inner ℂ (g x • f.val x) (k.val x) = inner ℂ (f.val x) (c x • k.val x)
    rw [inner_smul_left, inner_smul_right]
