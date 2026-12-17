import OMAStatements.S_mo_256288
import Mathlib

/-!
Use the spectrum of two copies of the rationals. Evaluation gives two
distinct sections, and the coordinate idempotents give zero divisors.
-/

open AlgebraicGeometry CategoryTheory in
theorem OMA.solution : type_of% @OMA.S_mo_256288.main := by
  refine ⟨fun R => Module.Flat.torsion_eq_bot, ?_⟩
  let B := Bool → ℚ
  let d := CommRingCat.ofHom (algebraMap ℚ B)
  let a : B := fun i => if i then 1 else 0
  let b : B := fun i => if i then 0 else 1
  refine ⟨_, _, Spec.map d, ?_, ?_, ?_, ?_⟩
  · infer_instance
  · apply HasRingHomProperty.Spec_iff.mpr
    exact RingHom.etale_algebraMap.mpr (inferInstance : Algebra.Etale ℚ (Bool → ℚ))
  · intro hi
    let e (i : Bool) := CommRingCat.ofHom (Pi.evalRingHom (fun _ : Bool => ℚ) i)
    have he : e true = e false := by
      apply Spec.map_injective
      apply (cancel_mono (Spec.map d)).mp
      rw [← Spec.map_comp, ← Spec.map_comp]
      rfl
    have hh := DFunLike.congr_fun (congrArg CommRingCat.Hom.hom he) a
    exact one_ne_zero (show (1 : ℚ) = 0 from hh)
  · let e := (Scheme.ΓSpecIso (CommRingCat.of B)).inv.hom
    have hi : Function.Injective e := by
      intro x y h
      have hh := congrArg (Scheme.ΓSpecIso (CommRingCat.of B)).hom.hom h
      change ((Scheme.ΓSpecIso (CommRingCat.of B)).inv ≫
        (Scheme.ΓSpecIso (CommRingCat.of B)).hom).hom x =
        ((Scheme.ΓSpecIso (CommRingCat.of B)).inv ≫
        (Scheme.ΓSpecIso (CommRingCat.of B)).hom).hom y at hh
      rw [Iso.inv_hom_id] at hh
      exact hh
    refine ⟨e a, e b, ?_, ?_, ?_⟩
    · rw [← map_zero e, ne_eq, hi.eq_iff]
      exact fun h => one_ne_zero (show (1 : ℚ) = 0 from congrFun h true)
    · rw [← map_zero e, ne_eq, hi.eq_iff]
      exact fun h => one_ne_zero (show (1 : ℚ) = 0 from congrFun h false)
    · have h : a * b = 0 := by
        funext i
        change a i * b i = 0
        cases i <;> simp [a, b]
      rw [← map_mul, h, map_zero]
