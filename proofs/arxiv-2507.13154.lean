import OMAStatements.S_arxiv_2507_13154
import Mathlib

/-!
Doubling is an additive endomorphism of the finite group A, so it is bijective iff injective iff
it has trivial kernel. If card A is odd, an element with x + x = 0 has order dividing gcd 2 (card A) = 1.
If card A is even, Cauchy's theorem gives an element of order 2, a nonzero element of the kernel.
A bijection of a discrete space preserves the counting measure: the preimage of s has the same
cardinality as its image s.
-/

open MeasureTheory in
theorem OMA.solution : type_of% @OMA.S_arxiv_2507_13154.main := by
  intro A _ _ _ _
  have key : Function.Injective (fun x : A => x + x) ↔ Odd (Fintype.card A) := by
    constructor
    · intro hinj
      by_contra hodd
      rw [Nat.not_odd_iff_even] at hodd
      have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
      obtain ⟨x, hx⟩ := exists_prime_addOrderOf_dvd_card 2 (even_iff_two_dvd.mp hodd)
      have h2 : x + x = 0 + 0 := by
        rw [← two_nsmul, ← hx, addOrderOf_nsmul_eq_zero, add_zero]
      have hx0 : x = 0 := hinj h2
      rw [hx0, addOrderOf_zero] at hx
      omega
    · intro hodd x y hxy
      have hxy' : x + x = y + y := hxy
      have h : 2 • (x - y) = 0 := by
        rw [two_nsmul, show (x - y) + (x - y) = (x + x) - (y + y) by abel, hxy', sub_self]
      have h1 : addOrderOf (x - y) ∣ 2 := addOrderOf_dvd_of_nsmul_eq_zero h
      have h2 : addOrderOf (x - y) ∣ Fintype.card A := addOrderOf_dvd_card
      have hg : Nat.gcd 2 (Fintype.card A) = 1 := (Odd.coprime_two_right hodd).symm
      have h3 : addOrderOf (x - y) = 1 := by
        have := Nat.dvd_gcd h1 h2
        rw [hg] at this
        exact Nat.dvd_one.mp this
      rw [AddMonoid.addOrderOf_eq_one_iff] at h3
      exact sub_eq_zero.mp h3
  have hbij : Function.Bijective (fun x : A => x + x) ↔ Odd (Fintype.card A) := by
    rw [← key]
    exact ⟨fun h => h.1, fun h => h.bijective_of_finite⟩
  refine ⟨hbij, fun hodd => ?_⟩
  have hb := hbij.mpr hodd
  have hm : Measurable (fun x : A => x + x) := Measurable.of_discrete
  refine ⟨hm, ?_⟩
  ext s hs
  rw [Measure.map_apply hm hs,
    ← Measure.count_injective_image hb.1 ((fun x : A => x + x) ⁻¹' s),
    Set.image_preimage_eq s hb.2]
