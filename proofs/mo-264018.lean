import OMAStatements.S_mo_264018
import Mathlib

/-!
Split the regularization equally. Weight the two regularized operators by
their relative determinants and apply operator log concavity to the
operators divided by these weights. Their log traces then coincide.
-/

open OMA.S_mo_264018 in
theorem OMA.solution : type_of% @OMA.S_mo_264018.main := by
  intro H _ _ _ M _ _ τ A B hA hB
  let T := Complex.reLm.comp (τ.toLinearMap.restrictScalars ℝ)
  have ht : T 1 = 1 := by
    change (τ.toLinearMap 1).re = 1
    rw [τ.normalized, Complex.one_re]
  let _ : PartialOrder M.toStarSubalgebra := CStarAlgebra.spectralOrder _
  let _ : StarOrderedRing M.toStarSubalgebra := CStarAlgebra.spectralOrderedRing _
  let _ : Preorder M.toStarSubalgebra := (CStarAlgebra.spectralOrder _).toPreorder
  let _ : LE M.toStarSubalgebra := (CStarAlgebra.spectralOrder _).toLE
  have compare (x : M.toStarSubalgebra) :
      0 ≤ x ↔ 0 ≤ (x : H →L[ℂ] H) := by
    have spec : spectrum ℝ x = spectrum ℝ (x : H →L[ℂ] H) := by
      ext z
      exact not_iff_not.mpr (M.toStarSubalgebra.coe_isUnit
        (a := algebraMap ℝ M.toStarSubalgebra z - x)).symm
    constructor
    · intro h
      have sa : IsSelfAdjoint x := IsSelfAdjoint.of_nonneg h
      have sa' : IsSelfAdjoint (x : H →L[ℂ] H) := sa.map M.toStarSubalgebra.subtype
      rw [StarOrderedRing.nonneg_iff_spectrum_nonneg (R := ℝ) _ sa',
        ← spec]
      exact fun _ hz => spectrum_nonneg_of_nonneg h hz
    · intro h
      have sa : IsSelfAdjoint x := Subtype.ext (IsSelfAdjoint.of_nonneg h).star_eq
      rw [StarOrderedRing.nonneg_iff_spectrum_nonneg (R := ℝ) _ sa, spec]
      exact fun _ hz => spectrum_nonneg_of_nonneg h hz
  have mono : Monotone T := by
    intro x y h
    apply sub_nonneg.mp
    rw [← map_sub]
    exact (τ.positive (y - x) ((compare _).mp (sub_nonneg.mpr h))).1
  let D := fun x : M.toStarSubalgebra => Real.exp (T (CFC.log x))
  have bound (x : M.toStarSubalgebra) (r : ℝ) (hr : 0 < r) :
      fugledeKadisonDet τ x ≤ D (x + r • 1) := by
    apply csInf_le _ (Set.mem_image_of_mem _ (show r ∈ Set.Ioi (0 : ℝ) from hr))
    exact ⟨0, by rintro _ ⟨u, _, rfl⟩; exact (Real.exp_pos _).le⟩
  apply le_csInf (Set.nonempty_Ioi.image _)
  rintro _ ⟨r, hr, rfl⟩
  have hp : 0 < r / 2 := half_pos hr
  let X := A + (r / 2) • 1
  let Y := B + (r / 2) • 1
  have hx : IsStrictlyPositive X :=
    IsStrictlyPositive.nonneg_add ((compare A).mpr hA) (IsStrictlyPositive.smul hp isStrictlyPositive_one)
  have hy : IsStrictlyPositive Y :=
    IsStrictlyPositive.nonneg_add ((compare B).mpr hB) (IsStrictlyPositive.smul hp isStrictlyPositive_one)
  refine (add_le_add (bound A _ hp) (bound B _ hp)).trans ?_
  change D X + D Y ≤ D (A + B + r • 1)
  have eq : A + B + r • (1 : M.toStarSubalgebra) = X + Y := by
    unfold X Y
    rw [add_add_add_comm A _ B _, ← add_smul, add_halves]
  rw [eq]
  let s := D X + D Y
  have pos (x : M.toStarSubalgebra) : 0 < D x := Real.exp_pos _
  have hs : 0 < s := add_pos (pos X) (pos Y)
  let a := D X / s
  let b := D Y / s
  have ha : 0 < a := div_pos (pos X) hs
  have hb : 0 < b := div_pos (pos Y) hs
  have hab : a + b = 1 := by
    unfold a b
    rw [← add_div, div_self hs.ne']
  have scale (x : M.toStarSubalgebra) (h : IsStrictlyPositive x) :
      T (CFC.log ((D x / s)⁻¹ • x)) = Real.log s := by
    rw [CFC.log_smul' x (inv_pos.mpr (div_pos (pos x) hs)) h,
      Algebra.algebraMap_eq_smul_one, map_add, map_smul, ht, smul_eq_mul, mul_one,
      Real.log_inv, Real.log_div (pos x).ne' hs.ne']
    unfold D
    rw [Real.log_exp]
    ring
  have hc := mono (CFC.concaveOn_log.2
    (IsStrictlyPositive.smul (inv_pos.mpr ha) hx)
    (IsStrictlyPositive.smul (inv_pos.mpr hb) hy) ha.le hb.le hab)
  rw [smul_inv_smul₀ ha.ne', smul_inv_smul₀ hb.ne', map_add, map_smul, map_smul,
    scale X hx, scale Y hy, ← add_smul, hab, one_smul] at hc
  exact (Real.log_le_iff_le_exp hs).mp hc
