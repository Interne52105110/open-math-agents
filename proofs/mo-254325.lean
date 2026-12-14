import OMAStatements.S_mo_254325
import Mathlib

/-!
Lift the first branch equation to power series. Reduction modulo epsilon
forces the multiplier of the node relation to vanish modulo epsilon.
The constant term then vanishes by locality, forcing the parameter to be zero.
-/

open OMA.S_mo_254325 MvPowerSeries in
theorem OMA.solution : type_of% @OMA.S_mo_254325.main := by
  intro k _ a d b f _ hf _ hy _
  have hxy : coordinate b 0 * coordinate b 1 = baseScalar b (parameter b) := by
    change Ideal.Quotient.mk (nodeIdeal b) (X 0) * Ideal.Quotient.mk (nodeIdeal b) (X 1) =
      Ideal.Quotient.mk (nodeIdeal b) (C (parameter b))
    rw [← map_mul, ← sub_eq_zero, ← map_sub, Ideal.Quotient.eq_zero_iff_mem]
    exact Ideal.subset_span (Set.mem_singleton (relation b))
  have he := congrArg f hxy
  have hc : f (baseScalar b (parameter b)) = baseScalar a (parameter b) :=
    f.commutes (parameter b)
  obtain ⟨w, hw⟩ := Ideal.mem_span_singleton'.mp hy
  rw [map_mul, hc, ← hw] at he
  obtain ⟨u, hu⟩ := Ideal.Quotient.mk_surjective (f (coordinate b 0))
  obtain ⟨v, hv⟩ := Ideal.Quotient.mk_surjective w
  have hlocal := DFunLike.congr_fun hf (coordinate b 0)
  change residue a (f (coordinate b 0)) = residue b (coordinate b 0) at hlocal
  rw [← hu] at hlocal
  simp [residue, coordinate, seriesResidue] at hlocal
  have hm : u * (v * C (DualNumber.eps : DualNumber k)) - C (parameter b) ∈ nodeIdeal a := by
    rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_mul, map_mul, hu, hv, sub_eq_zero]
    exact he
  obtain ⟨t, ht⟩ := Ideal.mem_span_singleton'.mp hm
  let π := (TrivSqZeroExt.fstHom k k k).toRingHom
  have hr := congrArg (MvPowerSeries.map π) ht
  simp [relation, parameter, π, DualNumber.eps, -DualNumber.inr_eq_smul_eps] at hr
  have ht0 : (constantCoeff t).fst = 0 := by
    have hx (i : Fin 2) : (X i : MvPowerSeries (Fin 2) k) ≠ 0 := by
      intro hi
      have h := congrArg (MvPowerSeries.coeff (Finsupp.single i 1)) hi
      simp at h
    have hz := congrArg constantCoeff (hr.resolve_right (not_or.mpr ⟨hx 0, hx 1⟩))
    rw [map_zero] at hz
    exact hz
  have hs := congrArg (fun z : Series k => (constantCoeff z).snd) ht
  simp [relation, parameter, DualNumber.eps, ht0, hlocal, -DualNumber.inr_eq_smul_eps] at hs
  have hb : b = 0 := hs
  subst b
  exact ⟨by apply AlgEquiv.refl⟩
