import OMAStatements.S_mo_223702
import Mathlib

/-!
Every term involving a positive index vanishes. Injectivity then gives
equality of quotient classes, whose relation supplies the torsion witness.
-/

open OMA.S_mo_223702 in
theorem OMA.solution : type_of% @OMA.S_mo_223702.main := by
  constructor
  · intro R _ _ p s h hp k hk
    have hz := h k hk
    rw [Finset.sum_eq_zero (fun j hj => by
      rw [hp j (Finset.mem_Ico.mp hj).1, mul_zero, zero_mul]), hp k hk] at hz
    simpa using hz
  · intro A _ R _ _ ph hi h0 a p ha h hp
    have e : toRat a = toRat (0 : A) := by
      apply hi
      rw [h0]
      funext k
      cases k with
      | zero => exact ha
      | succ k =>
        have hk : 1 ≤ k + 1 := Nat.succ_pos k
        have hz := h _ hk
        rw [Finset.sum_eq_zero (fun j hj => by
          rw [hp j (Finset.mem_Ico.mp hj).1, mul_zero, zero_mul]), hp _ hk] at hz
        simpa using hz
    obtain ⟨r, hr⟩ := Quotient.exact e
    change (r.val * 1) • a = (r.val * 1) • (0 : A) at hr
    exact ⟨r.val, r.property, by simpa using hr⟩
