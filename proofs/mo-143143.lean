import OMAStatements.S_mo_143143
import Mathlib

/-!
(→) The center of a nontrivial finite p-group is nontrivial, so by Cauchy it has an element
of order p; the cyclic subgroup it generates is central (hence normal) of order p.
(←) |G| = |G/K| * |K| = p ^ n * p, so G is a finite nontrivial p-group.
-/

theorem OMA.solution : type_of% @OMA.S_mo_143143.main := by
  intro p hp G _
  have : Fact p.Prime := ⟨hp⟩
  constructor
  · rintro ⟨hGf, hGn, hG⟩
    have hZ := hG.center_nontrivial
    have hdvd : p ∣ Nat.card (Subgroup.center G) :=
      ((hG.to_subgroup _).card_eq_or_dvd).resolve_left Finite.one_lt_card.ne'
    obtain ⟨z, hz⟩ := exists_prime_orderOf_dvd_card' p hdvd
    have hKc : Subgroup.zpowers (z : G) ≤ Subgroup.center G := Subgroup.zpowers_le.mpr z.2
    have hKn : (Subgroup.zpowers (z : G)).Normal :=
      ⟨fun n hn g => by
        rw [Subgroup.mem_center_iff.mp (hKc hn) g, mul_inv_cancel_right]
        exact hn⟩
    refine ⟨Subgroup.zpowers (z : G), hKn, hKc, ?_, inferInstance, hG.to_quotient _⟩
    rw [Nat.card_zpowers, Subgroup.orderOf_coe, hz]
  · rintro ⟨K, hKn, _, hcard, hfin, hpq⟩
    obtain ⟨n, hn⟩ := IsPGroup.iff_card.mp hpq
    have hGcard : Nat.card G = p ^ (n + 1) := by
      rw [Subgroup.card_eq_card_quotient_mul_card_subgroup K, hn, hcard, pow_succ]
    have hGf : Finite G :=
      Nat.finite_of_card_ne_zero (by rw [hGcard]; exact pow_ne_zero _ hp.ne_zero)
    refine ⟨hGf, ?_, IsPGroup.of_card hGcard⟩
    exact Finite.one_lt_card_iff_nontrivial.mp
      (by rw [hGcard]; exact Nat.one_lt_pow (Nat.succ_ne_zero n) hp.one_lt)
