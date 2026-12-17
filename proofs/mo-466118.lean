import OMAStatements.S_mo_466118
import Mathlib

/-!
Commute the first face past any later face and induct on the dimension.
All summands in the resolving average are therefore equal.
-/

open OMA.S_mo_466118 in
theorem OMA.solution : type_of% @OMA.S_mo_466118.main := by
  intro K _ _ C v n
  have hf (k : ℕ) (c : C.Cell (k+1)) (i : Fin (k+1)) :
      vassExt C v k (C.face k i true c) - vassExt C v k (C.face k i false c) =
      vassExt C v (k+1) c := by
    induction k with
    | zero =>
      have hi : i = 0 := by omega
      subst i
      rfl
    | succ k ih =>
      refine Fin.cases ?_ (fun j => ?_) i
      · rfl
      · rw [vassExt, vassExt, vassExt]
        have comm (a b : Bool) :
            C.face k ⟨0, Nat.zero_lt_succ k⟩ a (C.face (k+1) j.succ b c) =
            C.face k j b (C.face (k+1) ⟨0, Nat.zero_lt_succ (k+1)⟩ a c) :=
          C.face_comm k 0 (j.val+1) (by omega) (by omega) (by omega) a b c
        rw [comm, comm, comm, comm, ← ih _ j, ← ih _ j]
        abel
  have he (k : ℕ) : iterateDual C v k = vassExt C v k := by
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [iterateDual, ih]
      funext c
      unfold resolvingDual
      simp only [hf, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      exact mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k))
  rw [he, he]
  refine ⟨rfl, Iff.rfl, ?_⟩
  unfold IsFiniteType
  constructor
  · intro h c i
    exact sub_eq_zero.mp ((hf n c i).trans (h c))
  · intro h c
    exact (hf n c 0).symm.trans (sub_eq_zero.mpr (h c 0))
