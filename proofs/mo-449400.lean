import OMAStatements.S_mo_449400
import Mathlib

/-!
Step 1 (uniqueness): if `x i = z i`, the curve obtained from `y · x` by replacing its `i`-th
coordinate with that of `y · z` solves the equation from `x` (the field is decoupled), so it
equals `y · x`; hence `y s x i = y s z i`. So `y t x i = φ_i (x i)` with
`φ_i a := y t (fun _ => a) i` continuous. Step 2: `U x := ∑ i, ∫ a in 0..x i, φ_i a` has the
required derivative by the fundamental theorem of calculus.
-/

theorem OMA.solution : type_of% @OMA.S_mo_449400.main := by
  intro n F y hsol huniq hcont hsep t ht
  have hcoord : ∀ s ≥ (0 : ℝ), ∀ (x z : Fin n → ℝ) (i : Fin n), x i = z i →
      y s x i = y s z i := by
    intro s hs x z i hxz
    have hx0 : y 0 x = x := (hsol x).1
    have hz0 : y 0 z = z := (hsol z).1
    have hw : OMA.S_mo_449400.Solves F x (fun r => Function.update (y r x) i (y r z i)) := by
      refine ⟨?_, fun r hr => hasDerivWithinAt_pi.mpr fun j => ?_⟩
      · show Function.update (y 0 x) i (y 0 z i) = x
        rw [hx0, hz0, ← hxz]
        exact Function.update_eq_self i x
      · by_cases hj : j = i
        · subst hj
          convert hasDerivWithinAt_pi.mp ((hsol z).2 r hr) j using 1
          · exact funext fun _ => Function.update_self _ _ _
          · exact hsep _ _ _ (Function.update_self _ _ _)
        · convert hasDerivWithinAt_pi.mp ((hsol x).2 r hr) j using 1
          · exact funext fun _ => Function.update_of_ne hj _ _
          · exact hsep _ _ _ (Function.update_of_ne hj _ _)
    have h := congrFun (huniq x _ hw s hs) i
    exact ((Function.update_self i _ _).symm.trans h).symm
  have hφ : ∀ i : Fin n, Continuous (fun a : ℝ => y t (fun _ => a) i) := fun i =>
    (continuous_apply i).comp ((hcont t ht).comp (continuous_pi fun _ => continuous_id))
  refine ⟨fun x => ∑ i, ∫ a in (0 : ℝ)..(x i), y t (fun _ => a) i, fun x => ?_⟩
  refine HasFDerivAt.fun_sum fun i _ => ?_
  rw [hcoord t ht x (fun _ => x i) i rfl]
  have hd : HasDerivAt (fun b => ∫ a in (0 : ℝ)..b, y t (fun _ => a) i)
      (y t (fun _ => x i) i) (x i) := ((hφ i).integral_hasStrictDerivAt 0 (x i)).hasDerivAt
  exact HasDerivAt.comp_hasFDerivAt (f := fun v : Fin n → ℝ => v i) x hd (hasFDerivAt_apply i x)
