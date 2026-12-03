import OMAStatements.S_mo_142375
import Mathlib

/-!
Let K be the orthogonal complement of the kernel of A. By symmetry A maps H into K, and A is
coercive on K, so Lax-Milgram gives an isomorphism T of K with the inner product of A u and w
equal to the inner product of T u and w. The pseudoinverse is B f = T⁻¹ (P f), with P the
orthogonal projection onto K; then A (B f) = P f. This gives the least squares property, and
uniqueness follows from coercivity on K. Finally the inner product of B f and f equals the
inner product of A (B f) and B f, which is at least c times the squared norm of B f; on the
range of A, P f = f, so the norm of f is at most the norm of A times the norm of B f.
-/

open scoped RealInnerProductSpace in
theorem OMA.solution : type_of% @OMA.S_mo_142375.main := by
  intro H _ _ _ A hsym hco
  obtain ⟨c, hc, hcA⟩ := hco
  have hR : ∀ v : H, A v ∈ A.kerᗮ := by
    intro v
    rw [Submodule.mem_orthogonal]
    intro k hk
    have hk0 : A k = 0 := LinearMap.mem_ker.mp hk
    rw [← hsym, hk0, inner_zero_left]
  let bil : A.kerᗮ →L[ℝ] A.kerᗮ →L[ℝ] ℝ :=
    (innerSL ℝ : H →L[ℝ] H →L[ℝ] ℝ).bilinearComp (A.comp A.kerᗮ.subtypeL) A.kerᗮ.subtypeL
  have hbil : ∀ u w : A.kerᗮ, bil u w = ⟪A u, w⟫ := fun u w => rfl
  have hcoer : IsCoercive bil := by
    refine ⟨c, hc, fun u => ?_⟩
    rw [hbil]
    have h1 := hcA u u.2
    have h2 : ‖(u : H)‖ = ‖u‖ := rfl
    rw [h2] at h1
    nlinarith
  let T := hcoer.continuousLinearEquivOfBilin
  have hT : ∀ u w : A.kerᗮ, ⟪((T u : A.kerᗮ) : H), (w : H)⟫ = ⟪A u, w⟫ := by
    intro u w
    exact (IsCoercive.continuousLinearEquivOfBilin_apply hcoer u w).trans (hbil u w)
  let P := (A.kerᗮ).orthogonalProjectionOnto
  let B : H →L[ℝ] H := (A.kerᗮ).subtypeL.comp ((T.symm : A.kerᗮ →L[ℝ] A.kerᗮ).comp P)
  have hBK : ∀ f, B f ∈ A.kerᗮ := fun f => (T.symm (P f)).2
  have hE : ∀ f, A (B f) = (A.kerᗮ).starProjection f := by
    intro f
    have hBu : B f = ((T.symm (P f) : A.kerᗮ) : H) := rfl
    have hTu : T (T.symm (P f)) = P f := T.apply_symm_apply _
    have hd : A (T.symm (P f)) - (A.kerᗮ).starProjection f ∈ A.kerᗮ :=
      Submodule.sub_mem _ (hR _) (Submodule.starProjection_apply_mem _ f)
    have horth : ∀ w ∈ A.kerᗮ,
        ⟪A (T.symm (P f)) - (A.kerᗮ).starProjection f, w⟫ = 0 := by
      intro w hw
      have h1 : ⟪((P f : A.kerᗮ) : H), w⟫ = ⟪A (T.symm (P f)), w⟫ := by
        have := hT (T.symm (P f)) ⟨w, hw⟩
        rwa [hTu] at this
      rw [inner_sub_left, ← h1]
      exact sub_self _
    have h0 := horth _ hd
    rw [hBu]
    exact sub_eq_zero.mp (inner_self_eq_zero.mp h0)
  have hO : ∀ f, ∀ w ∈ A.kerᗮ, ⟪w, f - (A.kerᗮ).starProjection f⟫ = 0 :=
    fun f w hw => (Submodule.sub_starProjection_mem_orthogonal (K := A.kerᗮ) f) w hw
  have hpinv : OMA.S_mo_142375.IsPinv A ⇑B := by
    intro f
    refine ⟨hBK f, fun v => ?_⟩
    rw [hE f]
    exact hO f (A v) (hR v)
  have huniq : ∀ B' : H → H, OMA.S_mo_142375.IsPinv A B' → B' = ⇑B := by
    intro B' hB'
    funext f
    have hd : B' f - B f ∈ A.kerᗮ := Submodule.sub_mem _ (hB' f).1 (hBK f)
    have hAd : ∀ v, ⟪A v, A (B' f - B f)⟫ = 0 := by
      intro v
      have h1 := (hB' f).2 v
      have h2 := (hpinv f).2 v
      rw [map_sub]
      rw [inner_sub_right] at h1 h2 ⊢
      linarith
    have hA0 : A (B' f - B f) = 0 := inner_self_eq_zero.mp (hAd _)
    have hc0 := hcA _ hd
    rw [hA0, inner_zero_left] at hc0
    have hsq : ‖B' f - B f‖ ^ 2 ≤ 0 := by nlinarith
    have hsq0 : ‖B' f - B f‖ ^ 2 = 0 := le_antisymm hsq (sq_nonneg _)
    exact sub_eq_zero.mp (norm_eq_zero.mp ((pow_eq_zero_iff two_ne_zero).mp hsq0))
  have hkey : ∀ f, ⟪B f, f⟫ = ⟪A (B f), B f⟫ := by
    intro f
    have h1 := hO f (B f) (hBK f)
    rw [inner_sub_right, ← hE f] at h1
    linarith [real_inner_comm (A (B f)) (B f)]
  refine ⟨B, hpinv, huniq, fun f => ?_, c / (‖A‖ ^ 2 + 1), by positivity, ?_⟩
  · rw [hkey f]
    linarith [mul_nonneg hc.le (sq_nonneg ‖B f‖), hcA _ (hBK f)]
  · intro f hf
    obtain ⟨v, hv⟩ := LinearMap.mem_range.mp hf
    have hv' : A v = f := hv
    subst hv'
    have hsp : (A.kerᗮ).starProjection (A v) = A v :=
      Submodule.starProjection_eq_self_iff.mpr (hR v)
    have hAB : A (B (A v)) = A v := (hE _).trans hsp
    have hc1 := hcA _ (hBK (A v))
    have hnorm : ‖A v‖ ≤ ‖A‖ * ‖B (A v)‖ := by
      calc ‖A v‖ = ‖A (B (A v))‖ := by rw [hAB]
        _ ≤ ‖A‖ * ‖B (A v)‖ := A.le_opNorm _
    have hsq : ‖A v‖ ^ 2 ≤ (‖A‖ * ‖B (A v)‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hnorm 2
    rw [hkey, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_left hsq hc.le,
      mul_le_mul_of_nonneg_right hc1 (by positivity : (0 : ℝ) ≤ ‖A‖ ^ 2 + 1),
      mul_nonneg hc.le (sq_nonneg ‖B (A v)‖)]
