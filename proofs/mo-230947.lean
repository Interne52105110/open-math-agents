import OMAStatements.S_mo_230947
import Mathlib

/-!
Count ring homomorphisms into the field with two elements. A ring homomorphism from the group
ring of the integers is determined by its values on the integers, which are forced, and on the
elements `single a 1`, which are units and so must go to `1`. Hence there is only one such
homomorphism. The tensor algebra of the integers has at least two: the algebra maps extending the
zero map and the reduction map, which differ on the generator. An isomorphism would transport
these two to two different homomorphisms from the group ring, which is impossible.
-/

theorem OMA.solution : type_of% @OMA.S_mo_230947.main := by
  rintro ⟨e⟩
  have key : ∀ f g : AddMonoidAlgebra ℤ ℤ →+* ZMod 2, f = g := by
    intro f g
    have hu : ∀ (h : AddMonoidAlgebra ℤ ℤ →+* ZMod 2) (a : ℤ),
        h (AddMonoidAlgebra.single a 1) = 1 := by
      intro h a
      have h1 : h (AddMonoidAlgebra.single a 1) * h (AddMonoidAlgebra.single (-a) 1) = 1 := by
        rw [← map_mul, AddMonoidAlgebra.single_mul_single, add_neg_cancel, mul_one,
          ← AddMonoidAlgebra.one_def]
        exact map_one h
      generalize h (AddMonoidAlgebra.single a 1) = x at h1
      generalize h (AddMonoidAlgebra.single (-a) 1) = y at h1
      revert x y
      decide
    refine AddMonoidAlgebra.ringHom_ext ?_ ?_
    · intro b
      exact RingHom.congr_fun (RingHom.ext_int (f.comp AddMonoidAlgebra.singleZeroRingHom)
        (g.comp AddMonoidAlgebra.singleZeroRingHom)) b
    · intro a
      rw [hu f a, hu g a]
  let L : ℤ →ₗ[ℤ] ZMod 2 := (Int.castAddHom (ZMod 2)).toIntLinearMap
  have h := key ((TensorAlgebra.lift ℤ (0 : ℤ →ₗ[ℤ] ZMod 2)).toRingHom.comp e.symm.toRingHom)
    ((TensorAlgebra.lift ℤ L).toRingHom.comp e.symm.toRingHom)
  have h2 : TensorAlgebra.lift ℤ (0 : ℤ →ₗ[ℤ] ZMod 2) (TensorAlgebra.ι ℤ (1 : ℤ)) =
      TensorAlgebra.lift ℤ L (TensorAlgebra.ι ℤ (1 : ℤ)) := by
    have h3 := congrArg
      (fun φ : AddMonoidAlgebra ℤ ℤ →+* ZMod 2 => φ (e (TensorAlgebra.ι ℤ (1 : ℤ)))) h
    simpa using h3
  rw [TensorAlgebra.lift_ι_apply, TensorAlgebra.lift_ι_apply] at h2
  have h4 : L 1 = 1 := by
    show ((1 : ℤ) : ZMod 2) = 1
    exact Int.cast_one
  rw [h4, LinearMap.zero_apply] at h2
  exact zero_ne_one h2
