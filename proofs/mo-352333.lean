import OMAStatements.S_mo_352333
import Mathlib

/-!
For any morphism `f` along which pullbacks exist, post-composition with `f` on over categories is
left adjoint to pullback along `f`. Schemes have all pullbacks.
-/

theorem OMA.solution : type_of% @OMA.S_mo_352333.main :=
  fun _ _ _ => ⟨CategoryTheory.Over.mapPullbackAdj _⟩
