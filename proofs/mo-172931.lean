import OMAStatements.S_mo_172931
import Mathlib

/-!
If the derivative is nonzero on x, pairing with x and taking the derivative define an injection into the real plane by the cyclic identity. This contradicts the real dimension bound.
-/

theorem OMA.solution : type_of% @OMA.S_mo_172931.main := by
  intro E _ _ _ _ _ hd U ho hc ω hn s hs he p hp q hq
  refine ho.is_const_of_fderiv_eq_zero hc hs ?_ hp hq
  intro r hr
  apply ContinuousLinearMap.ext
  intro x
  change fderiv ℝ s r x = 0
  by_contra hx
  let l : E →ₗ[ℝ] ℝ :=
    { toFun := fun y => ω r ![y,x]
      map_add' := fun a b => (ω r).map_vecCons_add ![x] a b
      map_smul' := fun c a => (ω r).map_vecCons_smul ![x] c a }
  let f := (fderiv ℝ s r).toLinearMap.prod l
  have hi : Function.Injective f := by
    apply (injective_iff_map_eq_zero f).mpr
    intro y hy
    have h1 : fderiv ℝ s r y = 0 := congrArg Prod.fst hy
    have h2 : ω r ![y,x] = 0 := congrArg Prod.snd hy
    apply hn r hr y
    intro v
    have h := he r hr v y x
    rw [h1, h2, zero_mul, mul_zero, zero_add, zero_add] at h
    have swap : ![y,v] = ![v,y] ∘ Equiv.swap (0 : Fin 2) 1 := by
      funext i
      fin_cases i <;> rfl
    rw [swap, (ω r).map_swap _ (by decide : (0 : Fin 2) ≠ 1),
      (mul_eq_zero.mp h).resolve_left hx, neg_zero]
  have h := LinearMap.finrank_le_finrank_of_injective hi
  rw [← Module.finrank_mul_finrank ℝ ℂ E, Complex.finrank_real_complex,
    Module.finrank_prod, Module.finrank_self] at h
  omega
