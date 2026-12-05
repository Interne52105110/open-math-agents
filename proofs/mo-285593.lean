import OMAStatements.S_mo_285593
import Mathlib

/-!
Take the cylinder prespectrum `Z` with levels `I.obj (X n)` and structure maps
`swap ≫ diag ≫ I.map (H n)`. For each endpoint `b` the levelwise maps `(e b).app (X n)` are weak
equivalences by hypothesis, and they commute with the structure maps by the compatibility of
`swap` and `diag` with `e b`, naturality of `e b`, and the homotopy relation `e b ≫ H n = f b n`.
-/

open CategoryTheory in
theorem OMA.solution : type_of% @OMA.S_mo_285593.main := by
  intro C _ S I W e hW diag hdiag swap hswap X f H hH
  refine ⟨⟨fun n => I.obj (X n), fun n => swap (X n) ≫ diag (S.obj (X n)) ≫ I.map (H n)⟩,
    fun b => ⟨⟨fun n => (e b).app (X n), fun n => ?_⟩, fun n => hW b (X n)⟩⟩
  show S.map ((e b).app (X n)) ≫ swap (X n) ≫ diag (S.obj (X n)) ≫ I.map (H n) =
    f b n ≫ (e b).app (X (n + 1))
  rw [← Category.assoc, hswap b (X n), ← Category.assoc, hdiag b, Category.assoc,
    ← (e b).naturality (H n), Functor.id_map, ← Category.assoc, hH b n]
