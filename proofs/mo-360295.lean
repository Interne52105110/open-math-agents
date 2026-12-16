import OMAStatements.S_mo_360295
import Mathlib

/-!
Put a commutator on one edge. All additive evaluations vanish,
while two transpositions detect that the loop is nontrivial.
-/

open OMA.S_mo_360295 in
theorem OMA.solution : type_of% @OMA.S_mo_360295.main := by
  let a := FreeGroup.of false
  let b := FreeGroup.of true
  let f : EdgeMap := fun i => if i = 0 then a*b*a⁻¹*b⁻¹ else 1
  refine ⟨f, fun _ => 1, 0, ?_, ?_, ?_⟩
  · intro c
    unfold pull₀
    simp
  · intro w
    funext i
    by_cases h : i = 0
    · simp [pull₁, f, h, delta]
    · simp [pull₁, f, h, delta]
  · simp [loop, f]
    intro h
    let g : Bool → Equiv.Perm (Fin 3) := fun t =>
      if t then Equiv.swap 1 2 else Equiv.swap 0 1
    have e := congrArg (FreeGroup.lift g) h
    simp only [a, b, map_mul, map_inv, FreeGroup.lift_apply_of, map_one] at e
    exact (by decide : g false * g true * (g false)⁻¹ * (g true)⁻¹ ≠ 1) e
