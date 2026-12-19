import OMAStatements.S_mo_286068
import Mathlib

/-!
Track the remainder plus the accumulated carries at each step.
Scale numerator and denominator together to apply the corestriction rule.
-/

open OMA.S_mo_286068 in
theorem OMA.solution : type_of% @OMA.S_mo_286068.main := by
  have hr : ∀ d e f m, 0 < d → restricted d e f m = e*f*m := by
    intro d e f m hd
    have aux : ∀ j, j*f % d + d * carries d f j = j*f := by
      intro j
      induction j with
      | zero => simp [carries]
      | succ j ih =>
        rw [carries, mul_add, Nat.succ_mul, ← Nat.mod_add_mod]
        have h := Nat.mod_add_div (j*f % d + f) d
        omega
    have h := aux d
    rw [Nat.mul_mod_right, zero_add] at h
    unfold restricted
    rw [Nat.eq_of_mul_eq_mul_left hd h]
    ring
  constructor
  · intro d e f m hd
    rw [hr d e f m hd]
    exact ⟨rfl, fun k => ⟨0, k, by ring⟩⟩
  · intro e f he hf Q cls cor eqv rule m d hd
    have hp : 0 < e*f*d := by positivity
    have h := rule m _ hp
    rw [hr _ _ _ _ hp] at h
    have heq := eqv (e*f*m) (e*f*d) m d hp hd ⟨0, 0, by ring⟩
    rwa [heq] at h
