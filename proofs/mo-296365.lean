import OMAStatements.S_mo_296365
import Mathlib

/-!
Fix a point p0 and A = g * p0, of degree N = g * d p0 ≥ g. For D of degree 0, Riemann-Roch applied to
D + A gives an effective E of degree N with D + A - E principal, so the class of D is the class of E - A.
Effective divisors of degree N are finitely many: their support lies in the finite set {p | d p ≤ N}
and their coefficients lie in [0, N].
-/

theorem OMA.solution : type_of% @OMA.S_mo_296365.main := by
  intro P _ d hd hfin principal g hRR
  have hadd : ∀ D D' : P →₀ ℤ, OMA.S_mo_296365.degree d (D + D') =
      OMA.S_mo_296365.degree d D + OMA.S_mo_296365.degree d D' := by
    intro D D'
    unfold OMA.S_mo_296365.degree
    exact Finsupp.sum_add_index' (fun _ => zero_mul _) (fun _ _ _ => add_mul _ _ _)
  obtain ⟨p0⟩ := ‹Nonempty P›
  obtain ⟨N, hAN, hgN⟩ : ∃ N : ℕ,
      OMA.S_mo_296365.degree d (Finsupp.single p0 (g : ℤ)) = N ∧ (g : ℤ) ≤ N := by
    refine ⟨g * d p0, ?_, ?_⟩
    · unfold OMA.S_mo_296365.degree
      rw [Finsupp.sum_single_index (zero_mul _)]
      exact (Nat.cast_mul g (d p0)).symm
    · have h1 : (1 : ℤ) ≤ d p0 := by exact_mod_cast hd p0
      rw [Nat.cast_mul]
      exact le_mul_of_one_le_right (Int.natCast_nonneg g) h1
  have hEff : Set.Finite {E : P →₀ ℤ | (∀ p, 0 ≤ E p) ∧ OMA.S_mo_296365.degree d E = N} := by
    apply Set.Finite.subset ((hfin N).toFinset.finsupp (fun _ => Finset.Icc (0 : ℤ) N)).finite_toSet
    rintro E ⟨hpos, hdeg⟩
    have hbound : ∀ p ∈ E.support, E p * d p ≤ N := by
      intro p hp
      rw [← hdeg]
      unfold OMA.S_mo_296365.degree Finsupp.sum
      exact Finset.single_le_sum (f := fun p => E p * (d p : ℤ))
        (fun i _ => mul_nonneg (hpos i) (Int.natCast_nonneg _)) hp
    rw [Finset.mem_coe, Finset.mem_finsupp_iff]
    refine ⟨fun p hp => ?_, fun p _ => ?_⟩
    · have h1 : (1 : ℤ) ≤ E p := by
        have h3 := Finsupp.mem_support_iff.mp hp
        have h4 := hpos p
        omega
      have h2 := hbound p hp
      rw [Set.Finite.mem_toFinset]
      show d p ≤ N
      have h5 : (d p : ℤ) ≤ N := by nlinarith [Int.natCast_nonneg (d p)]
      exact_mod_cast h5
    · rw [Finset.mem_Icc]
      refine ⟨hpos p, ?_⟩
      by_cases hp : p ∈ E.support
      · have h1 : (1 : ℤ) ≤ d p := by exact_mod_cast hd p
        have h2 := hbound p hp
        nlinarith [hpos p]
      · rw [Finsupp.notMem_support_iff.mp hp]
        exact Int.natCast_nonneg N
  apply Set.Finite.subset (hEff.image
    (fun E => QuotientAddGroup.mk' principal (E - Finsupp.single p0 (g : ℤ))))
  rintro _ ⟨D, hD, rfl⟩
  have hD0 : OMA.S_mo_296365.degree d D = 0 := hD
  have hD' : (g : ℤ) ≤ OMA.S_mo_296365.degree d (D + Finsupp.single p0 (g : ℤ)) := by
    rw [hadd, hAN, hD0, zero_add]
    exact hgN
  obtain ⟨E, hE1, hE2, hE3⟩ := hRR _ hD'
  refine ⟨E, ⟨hE1, by rw [hE2, hadd, hAN, hD0, zero_add]⟩, ?_⟩
  show QuotientAddGroup.mk' principal (E - Finsupp.single p0 (g : ℤ)) =
    QuotientAddGroup.mk' principal D
  rw [QuotientAddGroup.mk'_apply, QuotientAddGroup.mk'_apply, QuotientAddGroup.eq]
  have h6 : -(E - Finsupp.single p0 (g : ℤ)) + D = D + Finsupp.single p0 (g : ℤ) - E := by abel
  rw [h6]
  exact hE3
