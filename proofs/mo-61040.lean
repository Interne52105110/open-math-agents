import OMAStatements.S_mo_61040
import Mathlib

/-!
Lift the angles of the generators to a homomorphism into the additive reals (the relator is a
product of commutators, killed in a commutative group). Its exponential agrees with the character,
so it differs from the given angle function by integer multiples of 2π, and being additive it
makes the winding cocycle a coboundary.
-/

theorem OMA.solution : type_of% @OMA.S_mo_61040.main := by
  intro g _ ρ θ hθ
  let f : OMA.S_mo_61040.Gen g → Multiplicative ℝ :=
    fun γ => Multiplicative.ofAdd (θ (PresentedGroup.of γ))
  have hrel : FreeGroup.lift f (OMA.S_mo_61040.rel g) = 1 := by
    unfold OMA.S_mo_61040.rel
    rw [map_list_prod, List.map_map]
    apply List.prod_eq_one
    intro x hx
    obtain ⟨i, -, rfl⟩ := List.mem_map.mp hx
    simp only [Function.comp_apply, map_mul, map_inv]
    rw [mul_comm (FreeGroup.lift f (FreeGroup.of (i, false))), mul_inv_cancel_right,
      mul_inv_cancel]
  let τ : OMA.S_mo_61040.Surface g →* Multiplicative ℝ :=
    PresentedGroup.toGroup (f := f) (fun r hr => by rw [Set.mem_singleton_iff.mp hr]; exact hrel)
  let E : Multiplicative ℝ →* Circle :=
    { toFun := fun m => Circle.exp (Multiplicative.toAdd m)
      map_one' := Circle.exp_zero
      map_mul' := fun a b => Circle.exp_add _ _ }
  have hE : E.comp τ = ρ := by
    apply PresentedGroup.ext
    intro γ
    change Circle.exp (Multiplicative.toAdd (τ (PresentedGroup.of γ))) = _
    rw [PresentedGroup.toGroup.of]
    exact hθ _
  have key : ∀ x, ∃ m : ℤ, θ x = Multiplicative.toAdd (τ x) + m * (2 * Real.pi) := by
    intro x
    apply Circle.exp_eq_exp.mp
    rw [hθ x, ← hE]
    rfl
  choose n hn using key
  refine ⟨n, fun x y => ?_⟩
  rw [hn x, hn y, hn (x * y), map_mul, toAdd_mul]
  push_cast
  ring
