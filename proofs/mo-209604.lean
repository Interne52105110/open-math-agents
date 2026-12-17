import OMAStatements.S_mo_209604
import Mathlib

/-!
Differentiate smooth fields along each axis and compose with the gamma maps.
A quadratic time coordinate times a constant spinor recovers that spinor after
two applications. On the kernel of the square the restriction is square-zero.
-/

open scoped ContDiff in
open OMA.S_mo_209604 in
theorem OMA.solution : type_of% @OMA.S_mo_209604.main := by
  intro n r γ hγ
  have smooth (f : smoothFields n r) : ContDiff ℝ ∞ f.val := f.property
  have diff (f : smoothFields n r) (x : Spacetime n) : DifferentiableAt ℝ f.val x :=
    (smooth f).differentiable (by simp) x
  let D : smoothFields n r →ₗ[ℂ] smoothFields n r :=
    { toFun := fun f => ⟨diracValue γ f.val, by
        change ContDiff ℝ ∞ (fun x => ∑ i, γ i (fderiv ℝ f.val x (axis i)))
        apply ContDiff.sum
        intro i _
        exact ((γ i).restrictScalars ℝ).contDiff.comp
          (((smooth f).fderiv_right (m := ∞) (by simp)).clm_apply
            (contDiff_const (c := axis i)))⟩
      map_add' := by
        intro f g
        apply Subtype.ext
        funext x
        change diracValue γ (f.val + g.val) x = diracValue γ f.val x + diracValue γ g.val x
        simp [diracValue, fderiv_add (diff f x) (diff g x), Finset.sum_add_distrib]
      map_smul' := by
        intro c f
        apply Subtype.ext
        funext x
        change diracValue γ (c • f.val) x = c • diracValue γ f.val x
        simp [diracValue, fderiv_const_smul (diff f x) c, Finset.smul_sum] }
  refine ⟨D, fun _ _ => rfl, ?_, ?_⟩
  · let t : Spacetime n → ℝ := fun x => x 0
    have ht : ContDiff ℝ ∞ t := contDiff_apply ℝ ℝ 0
    let v : Spinor r := fun _ => 1
    let f : smoothFields n r := ⟨fun x => (t * t) x • v,
      (ht.mul ht).smul contDiff_const⟩
    let w := γ 0 v + γ 0 v
    have hD : (D f).val = fun x => t x • w := by
      funext x
      have h := hasFDerivAt_apply (𝕜 := ℝ) 0 x
      change ∑ i, γ i (fderiv ℝ (fun y => (t * t) y • v) x (axis i)) = _
      rw [((h.mul h).smul_const v).fderiv, Finset.sum_eq_single 0]
      · change γ 0 ((t x * (axis 0 : Spacetime n) 0 + t x * (axis 0 : Spacetime n) 0) • v) = _
        have hs : γ 0 (t x • v) = t x • γ 0 v :=
          map_smul ((γ 0).restrictScalars ℝ) (t x) v
        simp only [axis, if_true, mul_one, add_smul, map_add, hs, w, smul_add]
      · intro i _ hi
        simp [axis, Ne.symm hi]
      · simp
    have hDD : (D (D f)).val 0 = v := by
      change diracValue γ (D f).val 0 = v
      rw [hD]
      unfold diracValue
      have h := hasFDerivAt_apply (𝕜 := ℝ) 0 (0 : Spacetime n)
      rw [(h.smul_const w).fderiv, Finset.sum_eq_single 0]
      · simpa [axis, w, metric] using hγ 0 0 v
      · intro i _ hi
        simp [axis, Ne.symm hi]
      · simp
    refine ⟨f, fun hz => ?_⟩
    rw [hz] at hDD
    have hv : (0 : ℂ) = 1 := congrFun hDD 0
    exact zero_ne_one hv
  · let K := LinearMap.ker (D.comp D)
    have hk (x : K) : D (D x.val) = 0 := x.property
    let δ : K →ₗ[ℂ] K := D.restrict (p := K) (q := K) (by
      intro x hx
      change D (D (D x)) = 0
      rw [hk ⟨x, hx⟩, map_zero])
    refine ⟨δ, fun _ => rfl, ?_⟩
    rintro _ ⟨x, rfl⟩
    exact Subtype.ext (hk x)

