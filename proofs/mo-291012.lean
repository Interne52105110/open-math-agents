import OMAStatements.S_mo_291012
import Mathlib

/-!
A table assigns a representative and two permutations to each binary grid.
The kernel checks every entry. The base-four counts of row and column
weights distinguish the representatives and are invariant under permutations.
-/

open OMA.S_mo_291012 in
theorem OMA.solution : type_of% @OMA.S_mo_291012.main := by
  let grid (a b c d e f : Fin 2) : Fin 2 → Fin 3 → Fin 2 := ![![a,b,c], ![d,e,f]]
  let rep : Fin 13 → Fin 2 → Fin 3 → Fin 2 :=
    ![grid 0 0 0 0 0 0,
      grid 0 0 0 0 0 1,
      grid 0 0 0 0 1 1,
      grid 0 0 0 1 1 1,
      grid 0 0 1 0 0 1,
      grid 0 0 1 0 1 0,
      grid 0 0 1 0 1 1,
      grid 0 0 1 1 1 0,
      grid 0 0 1 1 1 1,
      grid 0 1 1 0 1 1,
      grid 0 1 1 1 0 1,
      grid 0 1 1 1 1 1,
      grid 1 1 1 1 1 1]
  let R : Fin 2 → Equiv.Perm (Fin 2) := ![1, Equiv.swap 0 1]
  let C : Fin 6 → Equiv.Perm (Fin 3) :=
    ![1, Equiv.swap 0 1, Equiv.swap 0 2, Equiv.swap 1 2,
      (Equiv.swap 1 2).trans (Equiv.swap 0 1),
      (Equiv.swap 0 1).trans (Equiv.swap 1 2)]
  let pick : Fin 2 → Fin 2 → Fin 2 → Fin 2 → Fin 2 → Fin 2 → Fin 13 × Fin 2 × Fin 6 :=
    ![![![![![![(0, 0, 0), (1, 0, 0)], ![(1, 0, 3), (2, 0, 0)]],
      ![![(1, 0, 2), (2, 0, 1)], ![(2, 0, 2), (3, 0, 0)]]],
      ![![![(1, 1, 0), (4, 0, 0)], ![(5, 0, 0), (6, 0, 0)]],
      ![![(5, 0, 1), (6, 0, 1)], ![(7, 0, 0), (8, 0, 0)]]]],
      ![![![![(1, 1, 3), (5, 0, 3)], ![(4, 0, 3), (6, 0, 3)]],
      ![![(5, 0, 5), (7, 0, 3)], ![(6, 0, 5), (8, 0, 3)]]],
      ![![![(2, 1, 0), (6, 1, 0)], ![(6, 1, 3), (9, 0, 0)]],
      ![![(7, 1, 2), (10, 0, 0)], ![(10, 0, 3), (11, 0, 0)]]]]],
      ![![![![![(1, 1, 2), (5, 0, 4)], ![(5, 0, 2), (7, 0, 2)]],
      ![![(4, 0, 2), (6, 0, 4)], ![(6, 0, 2), (8, 0, 2)]]],
      ![![![(2, 1, 1), (6, 1, 1)], ![(7, 1, 3), (10, 0, 1)]],
      ![![(6, 1, 4), (9, 0, 1)], ![(10, 0, 4), (11, 0, 1)]]]],
      ![![![![(2, 1, 2), (7, 1, 0)], ![(6, 1, 5), (10, 0, 5)]],
      ![![(6, 1, 2), (10, 0, 2)], ![(9, 0, 2), (11, 0, 2)]]],
      ![![![(3, 1, 0), (8, 1, 0)], ![(8, 1, 3), (11, 1, 0)]],
      ![![(8, 1, 2), (11, 1, 1)], ![(11, 1, 2), (12, 0, 0)]]]]]]
  let Q := fun i => Quotient.mk (gridSetoid 2 3 2) (rep i)
  have onto : Function.Surjective Q := by
    have chk : ∀ a b c d e f : Fin 2,
        let t := pick a b c d e f
        ∀ i j, grid a b c d e f (R t.2.1 i) (C t.2.2 j) = rep t.1 i j := by
      unfold pick R C rep grid
      decide +kernel
    intro q
    refine Quotient.inductionOn q ?_
    intro g
    let t := pick (g 0 0) (g 0 1) (g 0 2) (g 1 0) (g 1 1) (g 1 2)
    have hg : grid (g 0 0) (g 0 1) (g 0 2) (g 1 0) (g 1 1) (g 1 2) = g := by
      funext i j
      fin_cases i <;> fin_cases j <;> rfl
    refine ⟨t.1, Quotient.sound ⟨R t.2.1, C t.2.2, ?_⟩⟩
    have h := chk (g 0 0) (g 0 1) (g 0 2) (g 1 0) (g 1 1) (g 1 2)
    rw [hg] at h
    exact h
  let key (g : Fin 2 → Fin 3 → Fin 2) : ℕ × ℕ :=
    (∑ i, 4 ^ (∑ j, (g i j).val), ∑ j, 4 ^ (∑ i, (g i j).val))
  have distinct : ∀ i j : Fin 13, key (rep i) = key (rep j) → i = j := by
    unfold key rep grid
    decide +kernel
  have inj : Function.Injective Q := by
    intro i j h
    obtain ⟨r, c, e⟩ := Quotient.exact h
    apply distinct
    apply Prod.ext
    · change (∑ a, 4 ^ (∑ b, (rep i a b).val) : ℕ) = ∑ a, 4 ^ (∑ b, (rep j a b).val)
      rw [← Equiv.sum_comp r (fun a => (4 : ℕ) ^ (∑ b, (rep j a b).val))]
      apply Finset.sum_congr rfl
      intro a _
      simp only [← e]
      rw [Equiv.sum_comp c (fun b => (rep j (r a) b).val)]
    · change (∑ b, 4 ^ (∑ a, (rep i a b).val) : ℕ) = ∑ b, 4 ^ (∑ a, (rep j a b).val)
      rw [← Equiv.sum_comp c (fun b => (4 : ℕ) ^ (∑ a, (rep j a b).val))]
      apply Finset.sum_congr rfl
      intro b _
      simp only [← e]
      rw [Equiv.sum_comp r (fun a => (rep j a (c b)).val)]
  constructor
  · rw [← Nat.card_congr (Equiv.ofBijective Q ⟨inj, onto⟩), Nat.card_fin]
  · norm_num
