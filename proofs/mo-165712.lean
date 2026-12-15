import OMAStatements.S_mo_165712
import Mathlib

/-!
The trivial line contributes only at index zero.
In a self convolution the two outside terms cancel at each step,
leaving at most the middle square.
-/

open OMA.S_mo_165712 in
theorem OMA.solution : type_of% @OMA.S_mo_165712.main := by
  have total (R : F2Ring) (n : ℕ) (M : OrientedMappingTorusSW R n) (k : ℕ) :
      M.total k = M.vert k := by
    have z (m : ℕ) (hm : m ≤ k) :
        sumRange R m (fun i => R.mul (M.vert i) (trivialLineSW R (k-i))) = R.zero := by
      induction m with
      | zero => rfl
      | succ m ih =>
        rw [sumRange, ih (by omega), R.zero_add, R.mul_comm, show k-m = (k-m-1)+1 by omega,
          trivialLineSW, R.zero_mul]
    rw [M.bundle_split, whitneySum, sumRange, z k le_rfl, R.zero_add, Nat.sub_self,
      trivialLineSW, R.mul_comm, R.one_mul]
  have conv (R : F2Ring) (w : ℕ → R.Carrier) (r : ℕ) :
      whitneySum R w w (2*r+1) = R.zero ∧
      whitneySum R w w (2*r) = R.mul (w r) (w r) := by
    have shift (m : ℕ) (f : ℕ → R.Carrier) :
        sumRange R (m+1) f = R.add (f 0) (sumRange R m (fun i => f (i+1))) := by
      induction m with
      | zero => exact R.add_comm R.zero (f 0)
      | succ m ih =>
        change R.add (sumRange R (m+1) f) (f (m+1)) =
          R.add (f 0) (R.add (sumRange R m (fun i => f (i+1))) (f (m+1)))
        rw [ih, R.add_assoc]
    have step (v : ℕ → R.Carrier) (m : ℕ) :
        whitneySum R v v (m+2) = whitneySum R (fun i => v (i+1)) (fun i => v (i+1)) m := by
      have mid (j : ℕ) (hj : j ≤ m+1) :
          sumRange R j (fun i => R.mul (v (i+1)) (v (m+2-(i+1)))) =
          sumRange R j (fun i => R.mul (v (i+1)) (v (m-i+1))) := by
        induction j with
        | zero => rfl
        | succ j ih =>
          rw [sumRange, sumRange, ih (by omega), show m+2-(j+1) = m-j+1 by omega]
      unfold whitneySum
      rw [sumRange, shift (m+1), mid _ le_rfl, Nat.sub_self, Nat.sub_zero,
        R.mul_comm (v (m+2)), R.add_comm, ← R.add_assoc, R.add_self, R.zero_add]
    induction r generalizing w with
    | zero =>
      constructor
      · change sumRange R 2 (fun i => R.mul (w i) (w (1-i))) = _
        rw [sumRange, sumRange, sumRange, R.zero_add, R.mul_comm (w 1), R.add_self]
      · exact R.zero_add _
    | succ r ih =>
      rw [show 2*(r+1)+1 = 2*r+1+2 by omega, show 2*(r+1) = 2*r+2 by omega, step, step w]
      exact ih (fun i => w (i+1))
  refine ⟨total, ?_, conv, ?_⟩
  · intro R n M k hk
    exact (total R n M k).trans (M.vert_rank k hk)
  · intro R n M k
    unfold pontryaginMod2
    rw [show 4*k = 2*(2*k) by omega, (conv R M.total (2*k)).2]
    exact ⟨rfl, fun h => by rw [total, M.vert_rank _ h, R.zero_mul]⟩
