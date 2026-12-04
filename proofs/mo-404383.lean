import OMAStatements.S_mo_404383
import Mathlib

/-!
On the three-element chain take `fstar = fshr = id`, `fbang = (0, 0, 1)` and `ffor = (1, 2, 2)`.
Both pairs are Galois connections, `fbang ≤ fshr`, and each of the three requested inequalities
fails: at `(X, Y) = (2, 0)`, at `(Y, Z) = (1, 0)` and at `(X, Y) = (2, 1)` respectively.
Everything is a finite check.
-/

theorem OMA.solution : type_of% @OMA.S_mo_404383.main := by
  refine ⟨id, id, fun x => if x = 2 then 1 else 0, fun x => if x = 0 then 1 else 2,
    GaloisConnection.id, ?_, fun _ _ => rfl, rfl, ?_, ?_, ?_, ?_⟩
  · intro a b
    revert a b
    decide
  · decide
  · decide
  · decide
  · decide
