import OMAStatements.S_mo_348770
import Mathlib

/-!
The unit one plus epsilon times the inverse coordinate reduces to one.
Every global multiplier restricts through the polynomial chart, so it
cannot have this nonzero coefficient at exponent minus one.
-/

open AlgebraicGeometry CategoryTheory in
open OMA.S_mo_348770 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_348770.main) := by
  intro h
  have chart (R : Type) [CommRing R] (s : Γ(projectiveLine R, ⊤)) :
      ∃ p : Polynomial R, Polynomial.toLaurent p = restrictOverlap R s := by
    unfold restrictOverlap overlap intoZeroChart
    rw [Scheme.Hom.comp_appTop, Category.assoc, Scheme.ΓSpecIso_naturality]
    exact ⟨(Scheme.ΓSpecIso _).hom ((zeroChart R).appTop s), rfl⟩
  let k := ZMod 2
  let e : DualNumber k := DualNumber.eps
  let t : LaurentPolynomial (DualNumber k) := AddMonoidAlgebra.single (-1) e
  have ht : t * t = 0 := by
    unfold t e
    rw [AddMonoidAlgebra.single_mul_single, DualNumber.eps_mul_eps]
    simp
  have hi : (1 + t) * (1 - t) = 1 := by
    rw [add_mul, one_mul, mul_sub, mul_one, ht]
    ring
  let u : Modification (DualNumber k) := ⟨1 + t, 1 - t, hi, by rw [mul_comm]; exact hi⟩
  have hs : specialize k 1 = specialize k u := by
    rw [map_one]
    apply Units.ext
    change 1 = AddMonoidAlgebra.mapRingHom ℤ (dualNumberQuotient k) (1 + t)
    have he : dualNumberQuotient k e = 0 := rfl
    unfold t
    rw [map_add, map_one, AddMonoidAlgebra.mapRingHom_single, he]
    simp
  obtain ⟨v, hv⟩ := h k 1 u hs
  obtain ⟨p, hp⟩ := chart _ (globalMultiplier v)
  rw [Units.val_one, mul_one, ← hp] at hv
  have hn : (-1 : ℤ) ∈ (Polynomial.toLaurent p).coeff.support := by
    rw [hv, Finsupp.mem_support_iff]
    change (1 + t).coeff (-1) ≠ 0
    have he : e ≠ 0 := by
      intro hh
      have hh' := congrArg TrivSqZeroExt.snd hh
      exact one_ne_zero (show (1 : k) = 0 from hh')
    change ((Finsupp.single (0 : ℤ) (1 : DualNumber k) + Finsupp.single (-1 : ℤ) e : ℤ →₀ DualNumber k) (-1)) ≠ 0
    rw [Finsupp.add_apply, Finsupp.single_eq_of_ne (by decide : (-1 : ℤ) ≠ 0),
      Finsupp.single_eq_same, zero_add]
    exact he
  rw [LaurentPolynomial.support_coeff_toLaurent, Finset.mem_map] at hn
  obtain ⟨n, _, hn⟩ := hn
  change (n : ℤ) = -1 at hn
  omega
