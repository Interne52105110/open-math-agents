import OMAStatements.S_mo_134810
import Mathlib

/-!
Lift units along the exponential covering. Uniqueness forces orbit invariance
and rules out a logarithm on the cut by exponential periodicity.
-/

open OMA.S_mo_134810 Complex in
theorem OMA.solution : type_of% @OMA.S_mo_134810.main := by
  intro E _ _ _ _ a ha hc
  let e₀ : E := Classical.arbitrary E
  have unique {u v : ℂ → ℂ} (hu : Continuous u) (hv : Continuous v)
      (he : ∀ z, exp (u z) = exp (v z)) (h : u 0 = v 0) : u = v :=
    isCoveringMap_exp.eq_of_comp_eq hu hv (funext fun z => Subtype.ext (he z)) 0 h
  refine ⟨?_, ?_, ?_⟩
  · intro p
    constructor
    · intro h
      have h1 := congrArg Prod.fst (h (Real.pi * I))
      have h2 := congrArg Prod.snd (h (-(Real.pi * I)))
      simp only [movePt, neg_neg, exp_pi_mul_I] at h1 h2
      apply Prod.ext
      · change p.1 = 0
        linear_combination -h1 / 2
      · change p.2 = 0
        linear_combination -h2 / 2
    · rintro rfl z
      simp [movePt]
  · intro f hf hn hi
    let x : E × Plane := (e₀,0)
    obtain ⟨L, ⟨_,hl⟩, _⟩ := isCoveringMapOn_exp.existsUnique_continuousMap_lifts
      (⟨f,hf⟩ : C(E × Plane, ℂ)) (a₀ := x) (e₀ := log (f x)) (exp_log (hn x)) hn
    have eq (y : E × Plane) : exp (L y) = f y := congrFun hl y
    refine ⟨L, L.continuous, ?_, eq⟩
    intro z e p
    have h : (fun t => L (a t e, movePt t p)) = fun _ : ℂ => L (e,p) := by
      apply unique _ continuous_const
      · intro t
        rw [eq, eq, hi]
      · simp [ha, movePt]
      · exact L.continuous.comp ((hc e).prodMk (by unfold movePt; fun_prop))
    exact congrFun h z
  · refine ⟨fun x => 1 - x.2.1 * x.2.2, by fun_prop, ?_, by simp, fun _ p => p.property, ?_⟩
    · intro z e p
      dsimp [movePt]
      rw [mul_mul_mul_comm, ← exp_add, add_neg_cancel, exp_zero, one_mul]
    · rintro ⟨L,hL,h⟩
      let p : ℂ → Cut := fun z => ⟨(1,1-exp z), by simp [exp_ne_zero]⟩
      let u : ℂ → ℂ := fun z => L (e₀,p z)
      have hu (z : ℂ) : exp (u z) = exp z := by
        simpa [p, u] using h e₀ (p z)
      have eq : u = fun z => z + u 0 := by
        apply unique
        · unfold u p
          fun_prop
        · fun_prop
        · intro z
          rw [exp_add, hu, hu, exp_zero, mul_one]
        · simp
      have hp : p (2 * Real.pi * I) = p 0 := by
        apply Subtype.ext
        simp [p, exp_two_pi_mul_I]
      have he : u (2 * Real.pi * I) = u 0 := congrArg (fun q => L (e₀,q)) hp
      have ht := congrFun eq (2 * Real.pi * I)
      rw [he] at ht
      exact (mul_ne_zero (mul_ne_zero (by norm_num : (2 : ℂ) ≠ 0)
        (show (Real.pi : ℂ) ≠ 0 by exact_mod_cast Real.pi_ne_zero)) I_ne_zero) (by linear_combination -ht)
