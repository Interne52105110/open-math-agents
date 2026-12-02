import OMAStatements.S_mo_248720
import Mathlib

/-!
The statement fails for the empty manifold. The empty type is a manifold of every dimension, the
circle group acts on it smoothly and freely (both conditions are vacuous), and the orbit space
is again empty, hence Hausdorff, second countable and charted on Euclidean space of dimension
zero. With `g = 1`, `m = 0` and `q = 0` the claimed equality would read `0 + 1 = 0`.
-/

open scoped Manifold ContDiff in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_248720.main) := by
  intro h
  have act : MulAction Circle Empty :=
    { smul := fun _ x => x
      one_smul := fun x => x.elim
      mul_smul := fun _ _ x => x.elim }
  have cM : ChartedSpace (EuclideanSpace ℝ (Fin 0)) Empty := ChartedSpace.empty _ _
  have hs : ContMDiffSMul (𝓡 1) (𝓡 0) ∞ Circle Empty := ⟨contMDiff_of_subsingleton⟩
  have he : IsEmpty (MulAction.orbitRel.Quotient Circle Empty) :=
    ⟨fun q => Quotient.inductionOn' q (fun x => x.elim)⟩
  have key := h 1 0 0 Circle Empty (fun _ x => x.elim) inferInstance inferInstance
    (ChartedSpace.empty _ _)
  omega
