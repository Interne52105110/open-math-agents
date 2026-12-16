import OMAStatements.S_mo_225366
import Mathlib

/-!
On a neighbourhood of each admissible time and point, the flow law
identifies the composite tangent map with the tangent map at the sum.
Time translation thus identifies the inner derivative with the ordinary
first derivative at the translated time.
-/

open OMA.S_mo_225366 in
open Filter in
open scoped Manifold Topology in
theorem OMA.solution : type_of% @OMA.S_mo_225366.main := by
  intro n M _ _ _ φ g
  have hd (t : ℝ) (x : M) (h : (t,x) ∈ φ.domain) :
      MDifferentiableAt 𝓘(ℝ, Euc n) 𝓘(ℝ, Euc n) (φ.toFun t) x := by
    have H := (φ.smooth.contMDiffAt (φ.isOpen_domain.mem_nhds h)).mdifferentiableAt
      (by simp)
    have K : MDifferentiableAt 𝓘(ℝ, Euc n) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, Euc n))
        (fun y : M => (t,y)) x := mdifferentiableAt_const.prodMk mdifferentiableAt_id
    exact H.comp x K
  have near (x : M) : ∀ᶠ t : ℝ in 𝓝 0, (t,x) ∈ φ.domain :=
    (continuousAt_id.prodMk continuousAt_const) (φ.isOpen_domain.mem_nhds (φ.mem_zero x))
  have key : ∀ x u v, lieDerivative φ (lieDerivative φ (metricEval g)) x u v =
      deriv (deriv (pullbackAt φ (metricEval g) x u v)) 0 := by
    intro x u v
    apply Filter.EventuallyEq.deriv_eq
    filter_upwards [near x] with t ht
    let D := fun f : M → M => mfderiv 𝓘(ℝ, Euc n) 𝓘(ℝ, Euc n) f
    let F := pullbackAt φ (metricEval g) x u v
    change deriv (pullbackAt φ (metricEval g) (φ.toFun t x)
      (D (φ.toFun t) x u) (D (φ.toFun t) x v)) 0 = deriv F t
    have shift : deriv (fun s => F (s+t)) 0 = deriv F t := by
      rw [deriv_comp_add_const, zero_add]
    rw [← shift]
    apply Filter.EventuallyEq.deriv_eq
    have nt : ∀ᶠ s : ℝ in 𝓝 0, (s+t,x) ∈ φ.domain := by
      have hh : ContinuousAt (fun s : ℝ => (s+t,x)) 0 := by fun_prop
      exact hh (φ.isOpen_domain.mem_nhds (by simpa using ht))
    filter_upwards [near (φ.toFun t x), nt] with s hs hst
    have eq : φ.toFun (s+t) =ᶠ[𝓝 x] φ.toFun s ∘ φ.toFun t := by
      have ev (r : ℝ) (h : (r,x) ∈ φ.domain) : ∀ᶠ y in 𝓝 x, (r,y) ∈ φ.domain :=
        (show ContinuousAt (fun y : M => (r,y)) x by fun_prop)
          (φ.isOpen_domain.mem_nhds h)
      have ev' : ∀ᶠ y in 𝓝 x, (s,φ.toFun t y) ∈ φ.domain :=
        (continuousAt_const.prodMk (hd t x ht).continuousAt)
          (φ.isOpen_domain.mem_nhds hs)
      filter_upwards [ev t ht, ev', ev (s+t) hst] with y hy hy' hy''
      exact φ.map_add hy hy' hy''
    let A : M → Euc n → Euc n → ℝ := metricEval g
    change A (φ.toFun s (φ.toFun t x))
      (D (φ.toFun s) (φ.toFun t x) (D (φ.toFun t) x u))
      (D (φ.toFun s) (φ.toFun t x) (D (φ.toFun t) x v)) =
      A (φ.toFun (s+t) x) (D (φ.toFun (s+t)) x u) (D (φ.toFun (s+t)) x v)
    unfold D
    rw [eq.eq_of_nhds, eq.mfderiv_eq, mfderiv_comp x (hd s _ hs) (hd t x ht)]
    rfl
  exact ⟨key, by simp only [key]⟩
