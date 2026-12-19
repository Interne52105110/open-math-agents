import OMAStatements.S_mo_233870
import Mathlib

/-!
Transport the backward trajectory through B and then P to obtain a flat jet.
Apply the resulting intertwining identity to the backward R trajectory.
-/

open OMA.S_mo_233870 in
theorem OMA.solution : type_of% @OMA.S_mo_233870.main := by
  intro T F C X Y P Q B ho hb hn hp hj t R s f
  have inter (x) : P.atT t (B t x) = Y (P.atT t x) := by
    let y := P.atT t x
    have h := P.forward _ _ (hb _ _ (P.backward y))
    have eq := C.flat _ _ h (by
      intro r
      rw [hn, C.assoc (C.minus _), C.cancel, C.right, C.cancel, P.zero]) t
    dsimp only [y] at eq
    have neg (z) : P.atT (C.neg C.o) z = z := by
      have h0 := P.inv C.o z
      rwa [P.start] at h0
    rw [P.inv, P.start, ho, neg] at eq
    exact eq
  let y := R.atT s f
  have h := Q.forward _ _ (hj t _ _ (R.backward y))
  have eq := C.flat _ _ h (by
    intro r
    rw [hp, inter, C.cancel, Q.zero]) s
  have neg (z) : R.atT (C.neg C.o) z = z := by
    have h0 := R.inv C.o z
    rwa [R.start] at h0
  dsimp only [y] at eq
  rw [R.inv, Q.start, neg] at eq
  rw [eq, P.inv]
