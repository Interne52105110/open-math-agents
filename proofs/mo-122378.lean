import OMAStatements.S_mo_122378
import Mathlib

/-!
Define the label of `h x` at a path by recursion on the path: at the empty path it is the first
component of `f x`, and at `b :: xs` it is the label at `xs` of the tree of the left or right
successor of `x`. This satisfies the unfolding equation by definition, and any other solution
agrees with it by induction on the path.
-/

theorem OMA.solution : type_of% @OMA.S_mo_122378.main := by
  intro X f
  let g : List Bool → X → ℝ := fun xs =>
    List.rec (motive := fun _ => X → ℝ) (fun x => (f x).1)
      (fun b _ ih x => ih (cond b (f x).2.2 (f x).2.1)) xs
  refine ⟨fun x xs => g xs x, fun x => rfl, fun h' hh' => ?_⟩
  funext x
  show (fun xs => h' x xs) = fun xs => g xs x
  funext xs
  induction xs generalizing x with
  | nil => exact congrArg Prod.fst (hh' x)
  | cons b xs ih =>
    cases b
    · have h1 : h' x (false :: xs) = h' (f x).2.1 xs :=
        congrFun (congrArg (fun p => p.2.1) (hh' x)) xs
      exact h1.trans (ih (f x).2.1)
    · have h1 : h' x (true :: xs) = h' (f x).2.2 xs :=
        congrFun (congrArg (fun p => p.2.2) (hh' x)) xs
      exact h1.trans (ih (f x).2.2)
