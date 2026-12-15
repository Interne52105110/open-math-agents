import OMAStatements.S_mo_254433
import Mathlib

/-!
Evaluation commutes with repeated addition. Multiplication by p is injective
at zero on compatible sequences by shifting up one level and using inclusion.
-/

open OMA.S_mo_254433 in
theorem OMA.solution : type_of% @OMA.S_mo_254433.main := by
  have step {G : GaloisGroup} (M : GaloisAbModule G) (k : ℕ) (x : M.Carrier) :
      nsmul M (k+1) x = M.add (nsmul M k x) x := rfl
  have base {G : GaloisGroup} (M : GaloisAbModule G) (x : M.Carrier) :
      nsmul M 0 x = M.zero := rfl
  have mapN {G : GaloisGroup} {M N : GaloisAbModule G} (f : GaloisAbHom M N)
      (k : ℕ) (x : M.Carrier) : f.toFun (nsmul M k x) = nsmul N k (f.toFun x) := by
    induction k with
    | zero => exact f.map_zero
    | succ k ih => rw [nsmul, f.map_add, ih, step N k]
  refine ⟨fun _ _ _ => rfl, fun _ _ _ _ _ _ _ => rfl, ?_, ?_, ?_⟩
  · intro G p A B e
    exact ⟨⟨tateMap e.toHom, tateMap e.invHom,
      fun x => Subtype.ext (funext fun n => e.left_inv n (x.1 n)),
      fun x => Subtype.ext (funext fun n => e.right_inv n (x.1 n))⟩, rfl, rfl⟩
  · intro G p A m x
    let M := tateModule A
    have addN (i j : ℕ) : nsmul M (i+j) x = M.add (nsmul M i x) (nsmul M j x) := by
      induction j with
      | zero => rw [Nat.add_zero, base M, M.add_comm, M.zero_add]
      | succ j ih => rw [← Nat.add_assoc, nsmul, ih, M.add_assoc, step M j]
    have mulN (i j : ℕ) : nsmul M (j*i) x = nsmul M j (nsmul M i x) := by
      induction j with
      | zero => rw [Nat.zero_mul, nsmul, nsmul]
      | succ j ih => rw [Nat.succ_mul, addN, ih, step M j]
    induction m with
    | zero =>
      change nsmul M (p^0) x = M.zero → x = M.zero
      rw [pow_zero]
      change M.add M.zero x = M.zero → x = M.zero
      rw [M.zero_add]
      exact id
    | succ m ih =>
      intro h
      rw [pow_succ', mulN] at h
      apply ih
      generalize nsmul M (p^m) x = y at h ⊢
      apply Subtype.ext
      funext n
      apply A.incl_inj n
      change (A.incl n).toFun (y.1 n) = (A.incl n).toFun (A.level n).zero
      rw [← y.2 n, A.incl_proj, (A.incl n).map_zero]
      exact (mapN (tateEval A (n+1)) p y).symm.trans
        ((congrArg (tateEval A (n+1)).toFun h).trans (tateEval A (n+1)).map_zero)
  · intro G p A B φ n x
    exact ⟨(mapN (tateEval A n) _ x).trans (A.killed_by_pow n _), rfl⟩
