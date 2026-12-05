import OMAStatements.S_mo_218327
import Mathlib

/-!
The inverse is `r (y, γ) = k (1, y)`, which lies in the fibre since `f (k (1, y)) = h (1, f y) = x`.
`r ∘ cmp` is homotopic to the identity through `k (1 - t, y)` (which stays in the fibre because `h`
fixes `x`), and `cmp ∘ r` is homotopic to the identity through `(k (1 - t, y), s ↦ h (1 - t, γ s))`.
-/

theorem OMA.solution : type_of% @OMA.S_mo_218327.main := by
  intro Y X _ _ f x h k h0 h1 hx k0 hfk
  have hk1 : ∀ y, f (k (1, y)) = x := fun y => by rw [hfk, h1]
  have hfib : ∀ t (y : OMA.S_mo_218327.Fib f x), f (k (t, y.1)) = x := by
    intro t y
    rw [hfk, y.2, hx]
  let r : C(OMA.S_mo_218327.HF f x, OMA.S_mo_218327.Fib f x) :=
    ⟨fun p => ⟨k (1, p.1.1), hk1 _⟩, Continuous.subtype_mk (by fun_prop) _⟩
  refine ⟨r, ⟨?_⟩, ⟨?_⟩⟩
  · exact
      { toFun := fun q => ⟨k (unitInterval.symm q.1, q.2.1), hfib _ _⟩
        continuous_toFun := Continuous.subtype_mk (by fun_prop) _
        map_zero_left := fun y => by
          apply Subtype.ext
          show k (unitInterval.symm 0, y.1) = k (1, y.1)
          rw [unitInterval.symm_zero]
        map_one_left := fun y => by
          apply Subtype.ext
          show k (unitInterval.symm 1, y.1) = y.1
          rw [unitInterval.symm_one, k0] }
  · let g : C((unitInterval × OMA.S_mo_218327.HF f x) × unitInterval, X) :=
      ⟨fun q => h (unitInterval.symm q.1.1, q.1.2.1.2 q.2), by fun_prop⟩
    exact
      { toFun := fun q => ⟨(k (unitInterval.symm q.1, q.2.1.1), g.curry q), by
            show h (unitInterval.symm q.1, q.2.1.2 0) = f (k (unitInterval.symm q.1, q.2.1.1))
            rw [q.2.2.1, hfk], by
            show h (unitInterval.symm q.1, q.2.1.2 1) = x
            rw [q.2.2.2, hx]⟩
        continuous_toFun := Continuous.subtype_mk (by fun_prop) _
        map_zero_left := fun p => by
          refine Subtype.ext (Prod.ext ?_ (ContinuousMap.ext fun s => ?_))
          · show k (unitInterval.symm 0, p.1.1) = k (1, p.1.1)
            rw [unitInterval.symm_zero]
          · show h (unitInterval.symm 0, p.1.2 s) = x
            rw [unitInterval.symm_zero, h1]
        map_one_left := fun p => by
          refine Subtype.ext (Prod.ext ?_ (ContinuousMap.ext fun s => ?_))
          · show k (unitInterval.symm 1, p.1.1) = p.1.1
            rw [unitInterval.symm_one, k0]
          · show h (unitInterval.symm 1, p.1.2 s) = p.1.2 s
            rw [unitInterval.symm_one, h0] }
