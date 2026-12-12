import OMAStatements.S_mo_394677
import Mathlib

/-!
Use the additive degree `Finsupp.degree` (sum of the coefficients): it is additive,
vanishes only at `1`, and equals `1` on the generators. This gives trivial units and the
description of irreducibles (split off one generator `single a 1 ≤ x`). Unique factorization
is the equivalence `Multiset.toFinsupp`, since the product of the generators of `s` is
`ofAdd (toFinsupp s)`.
-/

theorem OMA.solution : type_of% @OMA.S_mo_394677.main := by
  intro α
  classical
  have hdeg : ∀ x y : Multiplicative (α →₀ ℕ),
      (Multiplicative.toAdd (x * y)).degree =
        (Multiplicative.toAdd x).degree + (Multiplicative.toAdd y).degree :=
    fun x y => map_add Finsupp.degree (Multiplicative.toAdd x) (Multiplicative.toAdd y)
  have hone : ∀ x : Multiplicative (α →₀ ℕ), (Multiplicative.toAdd x).degree = 0 ↔ x = 1 := by
    intro x
    rw [Finsupp.degree_eq_zero_iff]
    refine ⟨fun h => Multiplicative.toAdd.injective h, fun h => ?_⟩
    subst h
    rfl
  have hunit : ∀ y : Multiplicative (α →₀ ℕ), IsUnit y ↔ y = 1 := by
    intro y
    refine ⟨fun ⟨u, hu⟩ => ?_, fun h => h ▸ isUnit_one⟩
    have h1 := hdeg (u : Multiplicative (α →₀ ℕ)) ↑u⁻¹
    rw [u.mul_inv] at h1
    have h2 := (hone 1).mpr rfl
    rw [← hu]
    exact (hone _).mp (by omega)
  have hprod : ∀ s : Multiset α,
      (s.map fun a => Multiplicative.ofAdd (Finsupp.single a 1)).prod =
        Multiplicative.ofAdd (Multiset.toFinsupp s) := by
    intro s
    induction s using Multiset.induction_on with
    | empty => simp
    | cons a s ih =>
      rw [Multiset.map_cons, Multiset.prod_cons, ih, ← Multiset.singleton_add,
        Multiset.toFinsupp_add, Multiset.toFinsupp_singleton, ofAdd_add]
  refine ⟨inferInstance, fun u => Units.ext ((hunit _).mp u.isUnit), ?_, ?_⟩
  · intro x
    constructor
    · intro hx
      have hx1 : x ≠ 1 := fun h => hx.not_isUnit (h ▸ isUnit_one)
      have hx0 : Multiplicative.toAdd x ≠ 0 := fun h => hx1 (Multiplicative.toAdd.injective h)
      obtain ⟨a, ha⟩ := Finsupp.support_nonempty_iff.mpr hx0
      have hle : Finsupp.single a 1 ≤ Multiplicative.toAdd x :=
        Finsupp.single_le_iff.mpr (Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp ha))
      have hsplit : x = Multiplicative.ofAdd (Finsupp.single a 1) *
          Multiplicative.ofAdd (Multiplicative.toAdd x - Finsupp.single a 1) := by
        apply Multiplicative.toAdd.injective
        show Multiplicative.toAdd x =
          Finsupp.single a 1 + (Multiplicative.toAdd x - Finsupp.single a 1)
        exact (add_tsub_cancel_of_le hle).symm
      rcases hx.isUnit_or_isUnit hsplit with h | h
      · rw [hunit] at h
        have h3 := (hone _).mpr h
        rw [toAdd_ofAdd, Finsupp.degree_single] at h3
        exact absurd h3 one_ne_zero
      · rw [hunit] at h
        exact ⟨a, by rw [hsplit, h, mul_one]⟩
    · rintro ⟨a, rfl⟩
      refine ⟨?_, ?_⟩
      · rw [hunit]
        intro h
        have h3 := (hone _).mpr h
        rw [toAdd_ofAdd, Finsupp.degree_single] at h3
        exact one_ne_zero h3
      · intro y z hyz
        have hd := hdeg y z
        rw [← hyz, toAdd_ofAdd, Finsupp.degree_single] at hd
        rw [hunit, hunit, ← hone, ← hone]
        omega
  · intro x
    refine ⟨Finsupp.toMultiset (Multiplicative.toAdd x), ?_, ?_⟩
    · show x = _
      rw [hprod, Multiset.toFinsupp_eq_iff.mpr rfl, ofAdd_toAdd]
    · intro s hs
      rw [hprod] at hs
      rw [hs, toAdd_ofAdd, Multiset.toFinsupp_toMultiset]
