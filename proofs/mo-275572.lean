import OMAStatements.S_mo_275572
import Mathlib

/-!
Reflect the finite range to negate shifts and reverse the dual product.
At the special input the last Euler factor vanishes.
-/

open OMA.S_mo_275572 in
theorem OMA.solution : type_of% @OMA.S_mo_275572.main := by
  have prod : ∀ {K : Type} [CommRing K] (m : ℕ) (f : ℕ → K),
      prodFin m f = ∏ j ∈ Finset.range m, f j := by
    intro K _ m f
    induction m with
    | zero => simp [prodFin]
    | succ m ih => rw [prodFin, ih, Finset.prod_range_succ]
  have rev : ∀ m j, j < m → spehShift m (m-1-j) = -spehShift m j := by
    intro m j hj
    unfold spehShift
    rw [Nat.cast_sub (show j ≤ m-1 by omega)]
    ring
  refine ⟨?_, rev, ?_, ?_, ?_, ?_⟩
  · intro K _ d m a r T
    simp only [spehEulerInv, localEulerInv, mul_assoc]
  · intro m _
    have sum : ∀ n, sumFin n (spehShift m) = ∑ j ∈ Finset.range n, spehShift m j := by
      intro n
      induction n with
      | zero => simp [sumFin]
      | succ n ih => rw [sumFin, ih, Finset.sum_range_succ]
    rw [sum]
    have h : (∑ j ∈ Finset.range m, spehShift m j) =
        -(∑ j ∈ Finset.range m, spehShift m j) := by
      calc
        _ = ∑ j ∈ Finset.range m, spehShift m (m-1-j) :=
          (Finset.sum_range_reflect (spehShift m) m).symm
        _ = ∑ j ∈ Finset.range m, -spehShift m j :=
          Finset.sum_congr rfl fun j hj => rev m j (Finset.mem_range.mp hj)
        _ = _ := Finset.sum_neg_distrib (spehShift m)
    linarith
  · intro K _ m L D e h s
    simp only [spehCompletedL, prod, h, Finset.prod_mul_distrib]
    apply congrArg (_ * ·)
    rw [← Finset.prod_range_reflect (fun j => D (1-s + spehShift m j)) m]
    apply Finset.prod_congr rfl
    intro j hj
    rw [rev m j (Finset.mem_range.mp hj)]
    congr 1
    ring
  · intro K _ d a r T
    simp [spehEulerInv, localEulerInv, prodFin]
  · intro m hm
    have e : (2 : ℚ) ^ (1 - (m : ℤ)) < 1 :=
      zpow_lt_one_of_neg₀ (by norm_num) (by omega)
    constructor
    · unfold spehEulerInv
      rw [prod]
      apply Finset.prod_eq_zero (Finset.mem_range.mpr (show m-1 < m by omega))
      simp only [prodFin, one_mul]
      rw [← zpow_add₀ (by norm_num : (2 : ℚ) ≠ 0),
        show 2 * ((m-1 : ℕ) : ℤ) - ((m-1 : ℕ) : ℤ) + (1 - (m : ℤ)) = 0 by omega,
        zpow_zero, sub_self]
    · apply pow_ne_zero
      simpa [localEulerInv, prodFin] using (sub_ne_zero.mpr e.ne')
