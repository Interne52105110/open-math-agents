import OMAStatements.S_mo_444582
import Mathlib

/-!
Lift arbitrary values on the variables to polynomial representatives. The
resulting derivation preserves the ideal because both generators differentiate
to zero. Pullback is injective, and two independent vectors cannot inject
linearly into the base ring by commutativity.
-/

open MvPolynomial OMA.S_mo_444582 in
theorem OMA.solution : type_of% @OMA.S_mo_444582.main := by
  have pull (k : Type) [Field k] (A : Type) [CommRing A] [Algebra k A]
      (L : Type) [CommRing L] [Algebra k L] [Algebra A L] [IsScalarTower k A L]
      (h : Function.Surjective (algebraMap A L)) :
      Function.Injective (Derivation.compAlgebraMapL k A L L) := by
    intro D E he
    apply Derivation.ext
    intro x
    obtain ⟨a, rfl⟩ := h x
    exact DFunLike.congr_fun he a
  have iso (k : Type) [Field k] (p : ℕ) [CharP k p] (s t : k) :
      let L := MvPolynomial (Fin 2) k ⧸ insepIdeal k p s t
      Nonempty (Derivation k L L ≃ₗ[L] (Fin 2 → L)) := by
    let P := MvPolynomial (Fin 2) k
    let I := insepIdeal k p s t
    let L := P ⧸ I
    let q := Ideal.Quotient.mkₐ k I
    have hq := Ideal.Quotient.mkₐ_surjective k I
    let e : Derivation k L L →ₗ[L] (Fin 2 → L) :=
      { toFun := fun D i => D (q (X i))
        map_add' := by intros; rfl
        map_smul' := by intros; rfl }
    refine ⟨LinearEquiv.ofBijective e ⟨?_, ?_⟩⟩
    · intro D E he
      apply pull k P L hq
      apply MvPolynomial.derivation_ext
      exact fun i => congrFun he i
    · intro v
      choose w hw using fun i => hq (v i)
      let d : Derivation k P P := mkDerivation k w
      have hd (i : Fin 2) (a : k) : d (X i ^ p - C a) = 0 := by
        rw [map_sub, d.leibniz_pow, derivation_C, sub_zero, ← Nat.cast_smul_eq_nsmul k,
          CharP.cast_eq_zero k p, zero_smul]
      have hI : ∀ x, q x = 0 → q (d x) = 0 := by
        intro x hx
        have hx' : x ∈ I := Ideal.Quotient.eq_zero_iff_mem.mp hx
        obtain ⟨a,b,rfl⟩ := Ideal.mem_span_pair.mp hx'
        have h₀ : q (X 0 ^ p - C s) = 0 :=
          Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (by simp))
        have h₁ : q (X 1 ^ p - C t) = 0 :=
          Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (by simp))
        simp only [map_add, Derivation.leibniz, hd, smul_eq_mul, map_mul, h₀, h₁,
          map_zero, mul_zero, zero_mul, add_zero]
      refine ⟨Derivation.liftOfSurjective hq (d := d) hI, ?_⟩
      funext i
      change Derivation.liftOfSurjective hq (d := d) hI (q (X i)) = v i
      rw [Derivation.liftOfSurjective_apply]
      exact (congrArg q (mkDerivation_X k w i)).trans (hw i)
  refine ⟨iso, ?_, ?_⟩
  · intro k _ A _ _ L _ _ _ _ h
    exact ⟨_, pull k A L h, fun _ _ => rfl⟩
  · intro k _ p _ s t _ A _ _ _ _ h
    rintro ⟨g, hg⟩
    let L := MvPolynomial (Fin 2) k ⧸ insepIdeal k p s t
    obtain ⟨e⟩ := iso k p s t
    let f : (Fin 2 → L) →ₗ[L] L :=
      g.comp ((Derivation.compAlgebraMapL k A L L).comp e.symm.toLinearMap)
    have hf : Function.Injective f := hg.comp ((pull k A L h).comp e.symm.injective)
    let u : Fin 2 → L := ![1, 0]
    let v : Fin 2 → L := ![0, 1]
    have he : f v • u = f u • v := hf (by rw [map_smul, map_smul, smul_eq_mul,
      smul_eq_mul, mul_comm])
    have hu : f u = 0 := by simpa [u, v] using (congrFun he 1).symm
    have hz : u = 0 := hf (hu.trans (map_zero f).symm)
    exact one_ne_zero (show (1 : L) = 0 from congrFun hz 0)
