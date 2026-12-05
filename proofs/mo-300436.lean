import OMAStatements.S_mo_300436
import Mathlib

/-!
The torus matrix is block diagonal, so in the first-row expansion of the Pfaffian of the
consecutive range `[2i, 2i + 2n)` only the entry `(2i, 2i+1)` survives. Induction on `n`
gives the product of the variables `X i, ..., X (i+n-1)`.
-/

theorem OMA.solution : type_of% @OMA.S_mo_300436.main := by
  intro k
  let g : ℕ → MvPolynomial (Fin k) ℤ := fun a => if h : a < k then MvPolynomial.X ⟨a, h⟩ else 0
  have step : ∀ (n a : ℕ) (l : List ℕ) (hl : 0 < l.length),
      (∀ j : Fin l.length, j.val ≠ 0 → OMA.S_mo_300436.torus k a (l.get j) = 0) →
      OMA.S_mo_300436.pf (OMA.S_mo_300436.torus k) (n + 1) (a :: l) =
        OMA.S_mo_300436.torus k a (l.get ⟨0, hl⟩) *
          OMA.S_mo_300436.pf (OMA.S_mo_300436.torus k) n (l.eraseIdx 0) := by
    intro n a l hl hz
    rw [OMA.S_mo_300436.pf, Finset.sum_eq_single (⟨0, hl⟩ : Fin l.length)]
    · simp
    · intro j _ hj
      rw [hz j (fun h => hj (Fin.ext h)), mul_zero, zero_mul]
    · intro h
      exact absurd (Finset.mem_univ _) h
  have hg : ∀ i, i < k → OMA.S_mo_300436.torus k (2 * i) (2 * i + 1) = g i := by
    intro i hi
    have h1 : 2 * i / 2 < k := by omega
    have hfin : (⟨2 * i / 2, h1⟩ : Fin k) = ⟨i, hi⟩ := Fin.ext (Nat.mul_div_cancel_left i two_pos)
    unfold OMA.S_mo_300436.torus
    rw [dif_pos h1, if_pos (by omega), if_pos (by omega), hfin]
    simp only [g, dif_pos hi]
  have key : ∀ n i, i + n ≤ k → OMA.S_mo_300436.pf (OMA.S_mo_300436.torus k) n
      (List.range' (2 * i) (2 * n)) = ∏ j ∈ Finset.range n, g (i + j) := by
    intro n
    induction n with
    | zero => intro i _; simp [OMA.S_mo_300436.pf]
    | succ n ih =>
      intro i hin
      have hl : 0 < (List.range' (2 * i + 1) (2 * n + 1)).length := by simp
      have hz : ∀ j : Fin (List.range' (2 * i + 1) (2 * n + 1)).length, j.val ≠ 0 →
          OMA.S_mo_300436.torus k (2 * i) ((List.range' (2 * i + 1) (2 * n + 1)).get j) = 0 := by
        intro j hj
        have hne : ¬ (2 * i / 2 = (2 * i + 1 + 1 * j.val) / 2) := by omega
        rw [List.get_eq_getElem, List.getElem_range']
        unfold OMA.S_mo_300436.torus
        rw [dite_eq_right_iff]
        intro _
        rw [if_neg hne]
      have h0 : (List.range' (2 * i + 1) (2 * n + 1)).get ⟨0, hl⟩ = 2 * i + 1 := by simp
      have he : (List.range' (2 * i + 1) (2 * n + 1)).eraseIdx 0 =
          List.range' (2 * (i + 1)) (2 * n) := by
        rw [List.range'_succ, List.eraseIdx_cons_zero, show 2 * i + 1 + 1 = 2 * (i + 1) by ring]
      have hp : ∏ j ∈ Finset.range n, g (i + 1 + j) = ∏ j ∈ Finset.range n, g (i + (j + 1)) :=
        Finset.prod_congr rfl fun j _ => by rw [Nat.add_right_comm, Nat.add_assoc]
      rw [show 2 * (n + 1) = 2 * n + 1 + 1 by ring, List.range'_succ, step n (2 * i) _ hl hz,
        h0, he, ih (i + 1) (by omega), hg i (by omega), Finset.prod_range_succ', hp, add_zero,
        mul_comm]
  have hk := key k 0 (by omega)
  rw [Nat.mul_zero] at hk
  unfold OMA.S_mo_300436.eulerClassPolynomial
  rw [List.range_eq_range', hk, ← Fin.prod_univ_eq_prod_range (fun j => g (0 + j)) k]
  exact Finset.prod_congr rfl fun i _ => by simp [g]
