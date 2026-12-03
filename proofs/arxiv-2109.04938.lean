import OMAStatements.S_arxiv_2109_04938
import Mathlib

/-!
The automorphism attached to the residue -1 sends a primitive root of unity zeta to zeta ^ n,
its inverse; composed with the embedding e it agrees with complex conjugation on zeta, hence on
the whole cyclotomic field. Since e is injective, a character value is real exactly when it is
fixed by that automorphism. The second part is pure group theory: residueAut is multiplicative.
-/

theorem OMA.solution : type_of% @OMA.S_arxiv_2109_04938.main := by
  intro n K G V _ _ _ _ _ _ _ _ ρ e χ he
  have hmem : ∀ u, u ∈ OMA.S_arxiv_2109_04938.definingResidues n χ ↔
      ∀ g, OMA.S_arxiv_2109_04938.residueAut n K u (χ g) = χ g := fun _ => Iff.rfl
  refine ⟨?_, ?_⟩
  · set σ := OMA.S_arxiv_2109_04938.residueAut n K (-1) with hσdef
    have hζ := IsCyclotomicExtension.zeta_spec n.succ ℚ K
    set ζ := IsCyclotomicExtension.zeta n.succ ℚ K with hζdef
    have hσ : hζ.autToPow ℚ σ = -1 := by
      exact MulEquiv.apply_symm_apply (IsCyclotomicExtension.autEquivPow K
        (Polynomial.cyclotomic.irreducible_rat (Nat.succ_pos n))) (-1)
    have hσζ : σ ζ = ζ ^ n := by
      have hspec := hζ.autToPow_spec ℚ σ
      rw [hσ, Units.val_neg, Units.val_one, ZMod.val_neg_one] at hspec
      exact hspec.symm
    have hw : (e ζ) ^ (n + 1) = 1 := by
      rw [← map_pow, hζ.pow_eq_one, map_one]
    have hnorm : ‖e ζ‖ = 1 := Complex.norm_eq_one_of_pow_eq_one hw (Nat.succ_ne_zero n)
    have h1 : e ζ * (starRingEnd ℂ) (e ζ) = 1 := by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hnorm]
      norm_num
    have hconj : (starRingEnd ℂ) (e ζ) = (e ζ) ^ n := by
      linear_combination (e ζ) ^ n * h1 - (starRingEnd ℂ) (e ζ) * hw
    have hext : e.comp (σ : K →ₐ[ℚ] K) = ((starRingEnd ℂ).toRatAlgHom).comp e :=
      AlgHom.ext_of_adjoin_eq_top (IsCyclotomicExtension.adjoin_primitive_root_eq_top hζ)
        (by
          intro x hx
          rw [Set.mem_singleton_iff] at hx
          subst hx
          show e (σ ζ) = (starRingEnd ℂ) (e ζ)
          rw [hσζ, map_pow, hconj])
    have hB : ∀ z, e (σ z) = (starRingEnd ℂ) (e z) := fun z => DFunLike.congr_fun hext z
    have hinj : Function.Injective e := (e : K →+* ℂ).injective
    rw [hmem]
    refine forall_congr' fun g => ?_
    rw [← Complex.conj_eq_iff_im, ← he g, ← hB (χ g)]
    exact ⟨fun h => hinj h, fun h => by rw [h]⟩
  · constructor
    · intro hneg u hu
      rw [hmem] at hneg hu ⊢
      intro g
      rw [neg_eq_neg_one_mul, map_mul, AlgEquiv.mul_apply, hu g, hneg g]
    · intro h
      have h1 : (1 : (ZMod n.succ)ˣ) ∈ OMA.S_arxiv_2109_04938.definingResidues n χ := by
        rw [hmem]
        intro g
        rw [map_one, AlgEquiv.one_apply]
      exact h 1 h1
