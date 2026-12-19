import OMAStatements.S_mo_458008
import Mathlib

/-!
Lift evaluation through the localization. Its distinguished unit is constant
on each polynomial curve, but takes different values at two scalar points.
-/

open OMA.S_mo_458008 MvPolynomial in
theorem OMA.solution : type_of% @OMA.S_mo_458008.main := by
  have hu : IsUnit (1 + a * b) := by
    simpa [z, a, b] using (IsLocalization.Away.algebraMap_isUnit z :
      IsUnit (algebraMap B A z))
  have points (T : Type) [CommRing T] [Algebra ℂ T] (x y : T) :
      fibre x y ↔ ∃! p : A →ₐ[ℂ] T, p a = x ∧ p b = y := by
    constructor
    · intro h
      let e : B →ₐ[ℂ] T := aeval (fun i : Bool => if i then y else x)
      have he : IsUnit (e z) := by simpa [e, z] using h.1
      let p : A →ₐ[ℂ] T := IsLocalization.Away.liftAlgHom z he
      have hp (r : B) : p (algebraMap B A r) = e r :=
        IsLocalization.Away.lift_eq z (g := e.toRingHom) he r
      have pa : p a = x := by simp [a, hp, e]
      have pb : p b = y := by simp [b, hp, e]
      refine ⟨p, ⟨pa, pb⟩, ?_⟩
      intro q hq
      apply IsLocalization.algHom_ext (Submonoid.powers z)
      apply MvPolynomial.algHom_ext
      intro i
      cases i
      · exact hq.1.trans pa.symm
      · exact hq.2.trans pb.symm
    · rintro ⟨p, ⟨rfl, rfl⟩, _⟩
      have h : IsUnit (1 + p a * p b) := by simpa using hu.map p
      exact ⟨h, by rwa [mul_comm], by rw [mul_comm]⟩
  refine ⟨fun T _ _ x y => ⟨points T x y, ?_⟩, ?_, ?_⟩
  · intro g
    constructor <;> rw [mul_right_comm, Units.mul_inv, one_mul]
  · have : Algebra.Smooth ℂ B := by constructor <;> infer_instance
    have : Algebra.Smooth B A := Algebra.Smooth.of_isLocalization_Away z
    exact Algebra.Smooth.comp ℂ B A
  · rintro ⟨c, hc⟩
    have same (p : A →ₐ[ℂ] ℂ) : c (1 + a*b) = p (1 + a*b) := by
      obtain ⟨f, hf⟩ := hc p
      obtain ⟨r, _, hr⟩ := Polynomial.isUnit_iff.mp (hu.map f)
      rw [← (hf _).1, ← (hf _).2, ← hr, Polynomial.eval_C, Polynomial.eval_C]
    obtain ⟨p, hp, _⟩ := (points ℂ 0 0).mp (by simp [fibre])
    obtain ⟨q, hq, _⟩ := (points ℂ 1 1).mp (by norm_num [fibre, isUnit_iff_ne_zero])
    have h := (same p).symm.trans (same q)
    norm_num [hp.1, hp.2, hq.1, hq.2] at h
