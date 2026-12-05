import OMAStatements.S_mo_190931
import Mathlib

/-!
A ring hom out of a field is injective, so points related by a field hom have the same kernel.
Conversely, for a prime kernel p, the fraction field of A/p embeds in both residue fields
(common source), and a residue field of the tensor product of the two fields over A/p
(nontrivial since both maps are injective) is a common target. The kernel map gives
the bijection with the prime spectrum, surjective via the fraction field of A/p.
-/

open TensorProduct in
theorem OMA.solution : type_of% @OMA.S_mo_190931.main := by
  intro A _
  have hK : ∀ (x z : OMA.S_mo_190931.Point A) (i : z.K →+* x.K), i.comp z.map = x.map →
      RingHom.ker x.map = RingHom.ker z.map := by
    intro x z i h
    ext a
    rw [RingHom.mem_ker, RingHom.mem_ker, ← h, RingHom.comp_apply, map_eq_zero]
  refine ⟨fun x y => ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩, ?_⟩
  · rintro ⟨z, i, j, hi, hj⟩
    exact (hK x z i hi).trans (hK y z j hj).symm
  · intro h
    have hp : (RingHom.ker x.map).IsPrime := RingHom.ker_isPrime x.map
    have Hy : ∀ a ∈ RingHom.ker x.map, y.map a = 0 := fun a ha => by
      rw [h] at ha
      exact ha
    have hgx := RingHom.kerLift_injective x.map
    have hgy := RingHom.lift_injective_of_ker_le_ideal (RingHom.ker x.map) Hy h.ge
    let z : OMA.S_mo_190931.Point A := OMA.S_mo_190931.Point.mk
      (FractionRing (A ⧸ RingHom.ker x.map))
      ((algebraMap (A ⧸ RingHom.ker x.map) (FractionRing (A ⧸ RingHom.ker x.map))).comp
        (Ideal.Quotient.mk _))
    refine ⟨z, IsFractionRing.lift (K := z.K) hgx, IsFractionRing.lift (K := z.K) hgy, ?_, ?_⟩
    · exact RingHom.ext fun a =>
        (IsFractionRing.lift_algebraMap hgx _).trans (RingHom.kerLift_mk x.map a)
    · exact RingHom.ext fun a =>
        (IsFractionRing.lift_algebraMap hgy _).trans (Ideal.Quotient.lift_mk _ _ _)
  · rintro ⟨z, i, j, hi, hj⟩
    exact (hK z x i hi).symm.trans (hK z y j hj)
  · intro h
    have hp : (RingHom.ker x.map).IsPrime := RingHom.ker_isPrime x.map
    have Hy : ∀ a ∈ RingHom.ker x.map, y.map a = 0 := fun a ha => by
      rw [h] at ha
      exact ha
    have hgx := RingHom.kerLift_injective x.map
    have hgy := RingHom.lift_injective_of_ker_le_ideal (RingHom.ker x.map) Hy h.ge
    let _ : Algebra (A ⧸ RingHom.ker x.map) x.K := (RingHom.kerLift x.map).toAlgebra
    let _ : Algebra (A ⧸ RingHom.ker x.map) y.K :=
      (Ideal.Quotient.lift (RingHom.ker x.map) y.map Hy).toAlgebra
    have : Nontrivial (x.K ⊗[A ⧸ RingHom.ker x.map] y.K) :=
      Algebra.TensorProduct.nontrivial_of_algebraMap_injective_of_isDomain _ x.K y.K hgx hgy
    obtain ⟨M, hM⟩ := Ideal.exists_maximal (x.K ⊗[A ⧸ RingHom.ker x.map] y.K)
    let i : x.K →+* (x.K ⊗[A ⧸ RingHom.ker x.map] y.K) ⧸ M :=
      (Ideal.Quotient.mk M).comp
        (Algebra.TensorProduct.includeLeft : x.K →ₐ[A ⧸ RingHom.ker x.map] _).toRingHom
    let j : y.K →+* (x.K ⊗[A ⧸ RingHom.ker x.map] y.K) ⧸ M :=
      (Ideal.Quotient.mk M).comp
        (Algebra.TensorProduct.includeRight : y.K →ₐ[A ⧸ RingHom.ker x.map] _).toRingHom
    refine ⟨@OMA.S_mo_190931.Point.mk A _ ((x.K ⊗[A ⧸ RingHom.ker x.map] y.K) ⧸ M)
      (Ideal.Quotient.field M) (i.comp x.map), i, j, rfl, ?_⟩
    ext a
    have e1 : x.map a = algebraMap (A ⧸ RingHom.ker x.map) x.K (Ideal.Quotient.mk _ a) :=
      (RingHom.kerLift_mk x.map a).symm
    have e2 : y.map a = algebraMap (A ⧸ RingHom.ker x.map) y.K (Ideal.Quotient.mk _ a) :=
      (Ideal.Quotient.lift_mk _ _ _).symm
    show j (y.map a) = i (x.map a)
    rw [e1, e2]
    exact congrArg (Ideal.Quotient.mk M)
      (((Algebra.TensorProduct.includeRight :
          y.K →ₐ[A ⧸ RingHom.ker x.map] x.K ⊗[A ⧸ RingHom.ker x.map] y.K).commutes _).trans
        ((Algebra.TensorProduct.includeLeft :
          x.K →ₐ[A ⧸ RingHom.ker x.map] x.K ⊗[A ⧸ RingHom.ker x.map] y.K).commutes _).symm)
  · let f : Quotient (OMA.S_mo_190931.kernelSetoid A) → PrimeSpectrum A :=
      Quotient.lift (fun x : OMA.S_mo_190931.Point A =>
        (⟨RingHom.ker x.map, RingHom.ker_isPrime x.map⟩ : PrimeSpectrum A))
        (fun _ _ hxy => PrimeSpectrum.ext hxy)
    have hinj : Function.Injective f := by
      rintro ⟨x⟩ ⟨y⟩ hxy
      exact Quotient.sound (congrArg PrimeSpectrum.asIdeal hxy)
    have hsurj : Function.Surjective f := by
      intro p
      have := p.isPrime
      refine ⟨Quotient.mk _ (OMA.S_mo_190931.Point.mk (FractionRing (A ⧸ p.asIdeal))
        ((algebraMap (A ⧸ p.asIdeal) (FractionRing (A ⧸ p.asIdeal))).comp
          (Ideal.Quotient.mk _))), PrimeSpectrum.ext ?_⟩
      show RingHom.ker ((algebraMap (A ⧸ p.asIdeal) (FractionRing (A ⧸ p.asIdeal))).comp
        (Ideal.Quotient.mk p.asIdeal)) = p.asIdeal
      ext a
      rw [RingHom.mem_ker, RingHom.comp_apply,
        map_eq_zero_iff _ (IsFractionRing.injective _ _), Ideal.Quotient.eq_zero_iff_mem]
    exact ⟨Equiv.ofBijective f ⟨hinj, hsurj⟩, fun _ => rfl⟩
