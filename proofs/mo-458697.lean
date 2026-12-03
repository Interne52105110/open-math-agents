import OMAStatements.S_mo_458697
import Mathlib

/-!
The functor `F` is not faithful. A finitely presented `ℤ`-algebra receiving a ring map from `ℚ`
is the zero ring: otherwise a residue field `K` of it is a finitely generated `ℤ`-algebra, hence
(`ℤ` is Jacobson) a finite `ℤ`-module, so `1/2 ∈ ℚ ⊆ K` would be integral over `ℤ`, which it is
not. Hence every `ℚ`-point of a finitely presented ring is unique, so the two distinct maps
`ℤ[X] → ℚ`, `X ↦ 0` and `X ↦ 1`, have the same image under `F`.
-/

open OMA.S_mo_458697 CategoryTheory Opposite in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_458697.main) := by
  rintro ⟨-, hfaith⟩
  have hJ : IsJacobsonRing ℤ := by
    rw [isJacobsonRing_iff_prime_eq]
    intro P hP
    by_cases hP0 : P = ⊥
    · subst hP0
      apply le_antisymm _ Ideal.le_jacobson
      intro x hx
      rw [Ideal.mem_jacobson_bot] at hx
      have hu := Int.isUnit_iff.mp (hx x)
      rw [Ideal.mem_bot]
      rcases hu with h | h
      · exact mul_self_eq_zero.mp (by linarith)
      · nlinarith
    · have hm : P.IsMaximal := Ideal.IsPrime.isMaximal hP hP0
      exact Ideal.jacobson_eq_self_of_isMaximal
  have L : ∀ (R : Type) [CommRing R] [Algebra.FiniteType ℤ R] (_ : ℚ →+* R), Subsingleton R := by
    intro R _ _ φ
    by_contra hns
    rw [not_subsingleton_iff_nontrivial] at hns
    obtain ⟨m, hm⟩ := Ideal.exists_maximal R
    let _ : Field (R ⧸ m) := Ideal.Quotient.field m
    have hft : Algebra.FiniteType ℤ (R ⧸ m) :=
      Algebra.FiniteType.of_surjective (Ideal.Quotient.mkₐ ℤ m)
        (Ideal.Quotient.mkₐ_surjective ℤ m)
    have hfin : Module.Finite ℤ (R ⧸ m) := finite_of_finite_type_of_isJacobsonRing ℤ (R ⧸ m)
    let ψ : ℚ →+* R ⧸ m := (Ideal.Quotient.mk m).comp φ
    have hψ : Function.Injective ψ := ψ.injective
    have h1 : IsIntegral ℤ (ψ.toIntAlgHom (1 / 2)) := IsIntegral.of_finite ℤ _
    have h1' : IsIntegral ℤ (1 / 2 : ℚ) := (isIntegral_algHom_iff ψ.toIntAlgHom hψ).mp h1
    obtain ⟨n, hn⟩ := IsIntegrallyClosed.isIntegral_iff.mp h1'
    have h2 : (2 : ℚ) * n = 1 := by rw [eq_intCast] at hn; rw [hn]; norm_num
    have h3 : (2 : ℤ) * n = 1 := by exact_mod_cast h2
    omega
  let g : ℚ → (CommRingCat.of (Polynomial ℤ) ⟶ CommRingCat.of ℚ) := fun c =>
    CommRingCat.ofHom (Polynomial.eval₂RingHom (Int.castRingHom ℚ) c)
  have hne : g 0 ≠ g 1 := by
    intro h
    have := congrArg (fun f => f.hom Polynomial.X) h
    simp [g] at this
  apply hne
  apply Quiver.Hom.op_inj
  apply hfaith.map_injective
  ext B h
  have hB : Algebra.FinitePresentation ℤ (ι.obj B) := B.property
  have hs : Subsingleton (ι.obj B) := L (ι.obj B) h.hom
  exact CommRingCat.hom_ext (RingHom.ext fun _ => @Subsingleton.elim _ hs _ _)
