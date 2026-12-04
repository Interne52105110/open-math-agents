import OMAStatements.S_mo_242004
import Mathlib

/-!
Every partition of n = 2g-2 has at most n parts (each part is at least 1), so d p ≤ 4g-3, with
equality for the all-ones partition. The one-part partition is different and contributes 2g more
to the sum, so the sum exceeds 4g-3.
-/

theorem OMA.solution : type_of% @OMA.S_mo_242004.main := by
  intro g hg d
  have hd : ∀ p, d p = 2*g+p.parts.card-1 := fun p => rfl
  have hcard : ∀ p : Nat.Partition (2*g-2), p.parts.card ≤ 2*g-2 := by
    intro p
    have h := Multiset.card_nsmul_le_sum (s := p.parts) (a := 1) (fun x hx => p.parts_pos hx)
    rw [smul_eq_mul, mul_one, p.parts_sum] at h
    exact h
  let p1 : Nat.Partition (2*g-2) :=
    { parts := Multiset.replicate (2*g-2) 1
      parts_pos := fun hi => by
        rw [Multiset.eq_of_mem_replicate hi]
        exact Nat.one_pos
      parts_sum := by
        rw [Multiset.sum_replicate, smul_eq_mul, mul_one] }
  have h1 : p1.parts.card = 2*g-2 := Multiset.card_replicate _ _
  have h2 : (Nat.Partition.indiscrete (2*g-2)).parts.card = 1 := by
    rw [Nat.Partition.indiscrete_parts (by omega)]
    rfl
  have hne : p1 ≠ Nat.Partition.indiscrete (2*g-2) := by
    intro h
    have := congrArg (fun p : Nat.Partition (2*g-2) => p.parts.card) h
    rw [h1, h2] at this
    omega
  have hd1 : d p1 = 4*g-3 := by
    rw [hd, h1]
    omega
  refine ⟨⟨⟨p1, hd1⟩, ?_⟩, ?_⟩
  · rintro _ ⟨p, rfl⟩
    rw [hd]
    have := hcard p
    omega
  · have hs := Finset.sum_le_sum_of_subset (f := d)
      (Finset.subset_univ ({p1, Nat.Partition.indiscrete (2*g-2)} : Finset _))
    rw [Finset.sum_pair hne, hd1, hd (Nat.Partition.indiscrete (2*g-2)), h2] at hs
    omega
