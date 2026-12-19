import OMAStatements.S_mo_414492
import Mathlib

/-!
Specialising the generic factor entries at a point `z` maps the discrepancy to
`pencil (products r z) - f`. If `1` is not in the test ideal, a maximal ideal containing it is
the vanishing ideal of a point (Nullstellensatz), which gives factors with the right pencil.
Conversely, a matrix of rank `ρ` factors through `Fin ρ` (via a basis of its column span), and
the test ideal for these ranks lies in the kernel of evaluation at the factor entries.
-/

theorem OMA.solution : type_of% @OMA.S_mo_414492.main := by
  intro F I _ _ _ f d k
  have hspec : ∀ (r : I → Fin (k + 1)) (z : OMA.S_mo_414492.Params d r → F),
      MvPolynomial.map (MvPolynomial.eval z) (OMA.S_mo_414492.discrepancy f d r) =
        OMA.S_mo_414492.pencil (OMA.S_mo_414492.products r z) - f := by
    intro r z
    rw [OMA.S_mo_414492.discrepancy, map_sub]
    congr 1
    · rw [OMA.S_mo_414492.pencil, OMA.S_mo_414492.pencil, RingHom.map_det]
      congr 1
      ext a b
      simp [OMA.S_mo_414492.products, Matrix.mul_apply]
    · refine MvPolynomial.ext _ _ fun m => ?_
      rw [MvPolynomial.coeff_map, MvPolynomial.coeff_map, MvPolynomial.eval_C]
  have hfac : ∀ N : Matrix (Fin d) (Fin d) F, ∃ (U : Matrix (Fin d) (Fin N.rank) F)
      (V : Matrix (Fin N.rank) (Fin d) F), U * V = N := by
    intro N
    let W := Submodule.span F (Set.range N.col)
    let b := Module.finBasisOfFinrankEq F W (Matrix.rank_eq_finrank_span_cols N).symm
    refine ⟨Matrix.of fun a j => (b j : Fin d → F) a,
      Matrix.of fun j c => b.repr ⟨N.col c, Submodule.subset_span ⟨c, rfl⟩⟩ j, ?_⟩
    ext a c
    have h := b.sum_repr ⟨N.col c, Submodule.subset_span ⟨c, rfl⟩⟩
    have h2 := congrArg (fun w : W => (w : Fin d → F) a) h
    simp only [Submodule.coe_sum, Submodule.coe_smul, Finset.sum_apply, Pi.smul_apply,
      smul_eq_mul] at h2
    rw [Matrix.mul_apply]
    simp only [Matrix.of_apply]
    refine Eq.trans (Finset.sum_congr rfl fun j _ => mul_comm _ _) ?_
    exact h2
  constructor
  · rintro ⟨A, hA, hpen⟩
    choose U V hUV using fun i => hfac (A i)
    let r : I → Fin (k + 1) := fun i => ⟨(A i).rank, Nat.lt_succ_of_le (hA i)⟩
    let z : OMA.S_mo_414492.Params d r → F :=
      fun p => Sum.elim (fun q => U p.1 q.1 q.2) (fun q => V p.1 q.1 q.2) p.2
    have hprod : OMA.S_mo_414492.products r z = A := by
      funext i
      rw [← hUV i]
      rfl
    refine ⟨r, fun h1 => ?_⟩
    have hle : OMA.S_mo_414492.testIdeal f d r ≤ RingHom.ker (MvPolynomial.eval z) := by
      show Ideal.span _ ≤ _
      rw [Ideal.span_le]
      rintro _ ⟨m, -, rfl⟩
      rw [SetLike.mem_coe, RingHom.mem_ker]
      show MvPolynomial.eval z (MvPolynomial.coeff m (OMA.S_mo_414492.discrepancy f d r)) = 0
      rw [← MvPolynomial.coeff_map, hspec r z, hprod, hpen, sub_self, MvPolynomial.coeff_zero]
    have h2 := hle h1
    rw [RingHom.mem_ker, map_one] at h2
    exact one_ne_zero h2
  · rintro ⟨r, hr⟩
    have hJ : OMA.S_mo_414492.testIdeal f d r ≠ ⊤ := fun h => hr ((Ideal.eq_top_iff_one _).mp h)
    obtain ⟨Mx, hMx, hJM⟩ := Ideal.exists_le_maximal _ hJ
    obtain ⟨z, hz⟩ := MvPolynomial.eq_vanishingIdeal_singleton_of_isMaximal F hMx
    have hvan : ∀ q ∈ OMA.S_mo_414492.testIdeal f d r, MvPolynomial.eval z q = 0 := by
      intro q hq
      have h1 := hJM hq
      rw [hz] at h1
      exact (MvPolynomial.mem_vanishingIdeal_singleton_iff z q).mp h1
    have hzero : MvPolynomial.map (MvPolynomial.eval z)
        (OMA.S_mo_414492.discrepancy f d r) = 0 := by
      ext m
      rw [MvPolynomial.coeff_map, MvPolynomial.coeff_zero]
      by_cases hm : m ∈ (OMA.S_mo_414492.discrepancy f d r).support
      · exact hvan _ (Ideal.subset_span ⟨m, hm, rfl⟩)
      · rw [MvPolynomial.notMem_support_iff.mp hm, map_zero]
    refine ⟨OMA.S_mo_414492.products r z, fun i => ?_, ?_⟩
    · rw [OMA.S_mo_414492.products]
      exact (Matrix.rank_mul_le_left _ _).trans
        ((Matrix.rank_le_width _).trans (Nat.lt_succ_iff.mp (r i).isLt))
    · rw [hspec r z] at hzero
      exact sub_eq_zero.mp hzero
