import OMAStatements.S_mo_154939
import Mathlib

/-!
Sign excludes the odd case. Conjugating the standard rotation by permutations
fixing zero gives six distinct cycles, exhausting the known count.
Check the product on this small Cartesian square.
-/

open Equiv Equiv.Perm Finset in
theorem OMA.solution : type_of% @OMA.S_mo_154939.main := by
  constructor
  · intro k hk σ a b hs ha hb he
    have h := congrArg sign he
    rw [map_mul, sign_of_cycleType' a, sign_of_cycleType' b, sign_of_cycleType' σ,
      ha, hb, hs, Multiset.map_replicate, Multiset.prod_replicate] at h
    simp [pow_mul, hk.neg_one_pow] at h
  · let c := fun p : Perm (Fin 4) => p * finRotate 4 * p⁻¹
    let s : Finset (Perm (Fin 4)) :=
      {c 1, c (swap 1 2), c (swap 1 3), c (swap 2 3),
        c (swap 1 2 * swap 2 3), c (swap 2 3 * swap 1 2)}
    have hc (p : Perm (Fin 4)) : (c p).cycleType = {4} := by
      unfold c
      rw [cycleType_conj]
      exact cycleType_finRotate_of_le (by decide)
    have hs : s = univ.filter (fun p : Perm (Fin 4) => p.cycleType = {4}) := by
      apply eq_of_subset_of_card_le
      · intro p hp
        simp only [s, mem_insert, mem_singleton] at hp
        rcases hp with rfl | rfl | rfl | rfl | rfl | rfl <;> exact mem_filter.mpr ⟨mem_univ _, hc _⟩
      · rw [card_of_cycleType_singleton (by decide) (by simp), Fintype.card_fin]
        change 6 ≤ s.card
        decide +kernel
    have hset : (univ.filter (fun p : Perm (Fin 4) × Perm (Fin 4) =>
        p.1.cycleType = {4} ∧ p.2.cycleType = {4} ∧
        p.1 * p.2 = swap 0 1 * swap 2 3)) =
        (s ×ˢ s).filter (fun p => p.1 * p.2 = swap 0 1 * swap 2 3) := by
      ext p
      simp [hs, and_assoc]
    rw [hset]
    decide +kernel
