import OMAStatements.S_mo_213162
import Mathlib

/-!
The maps are multiplication by `e w`, the quotient map, and the product of the factor maps
`R / (e w) -> R / (x i)` (which exist since `x i` divides `e w` when `i` is not in `w`).
Injectivity of `a` uses that `R` is a domain; exactness is the description of the kernel of the
quotient map; injectivity of `c` holds because pairwise non-associated primes dividing `u w`
force their product `e w` to divide `u w`.
-/

theorem OMA.solution : type_of% @OMA.S_mo_213162.main := by
  intro R _ _ n p h x hprime hnd W e Q T
  classical
  have hne : ∀ w : W, e w ≠ 0 := fun w =>
    Finset.prod_ne_zero_iff.2 fun i hi => (hprime i (Finset.mem_sdiff.1 hi).1).ne_zero
  have hdiv : ∀ (i : Fin n) (w : W), i ∈ h → i ∉ w.val → x i ∣ e w := fun i w hi hw =>
    Finset.dvd_prod_of_mem _ (Finset.mem_sdiff.2 ⟨hi, hw⟩)
  have hprod : ∀ (s : Finset (Fin n)) (v : R), s ⊆ h → (∀ i ∈ s, x i ∣ v) →
      ∏ i ∈ s, x i ∣ v := by
    intro s
    induction s using Finset.induction_on with
    | empty => intro v _ _; simp
    | insert j s hj ih =>
      intro v hs hv
      rw [Finset.prod_insert hj]
      obtain ⟨t, ht⟩ := ih v ((Finset.subset_insert j s).trans hs)
        fun i hi => hv i (Finset.mem_insert_of_mem hi)
      have hjh : j ∈ h := hs (Finset.mem_insert_self j s)
      have hxj : x j ∣ (∏ i ∈ s, x i) * t := ht ▸ hv j (Finset.mem_insert_self j s)
      rcases (hprime j hjh).dvd_or_dvd hxj with h1 | h1
      · obtain ⟨i, hi, hji⟩ := ((hprime j hjh).dvd_finsetProd_iff _).1 h1
        exact absurd hji (hnd j hjh i (hs (Finset.mem_insert_of_mem hi))
          (fun hji' => hj (hji' ▸ hi)))
      · obtain ⟨t', rfl⟩ := h1
        exact ⟨t', by rw [ht]; ring⟩
  have hle : ∀ (i : {i // i ∈ h}) (w : {w : W // i.val ∉ w.val}),
      Ideal.span {e w.val} ≤ LinearMap.ker (Ideal.span {x i.val}).mkQ := fun i w => by
    rw [Submodule.ker_mkQ]
    exact Ideal.span_singleton_le_span_singleton.2 (hdiv i.val w.val i.property w.property)
  let a : (W → R) →ₗ[R] (W → R) := LinearMap.pi fun w => e w • LinearMap.proj w
  let b : (W → R) →ₗ[R] Q := LinearMap.pi fun w => (Ideal.span {e w}).mkQ ∘ₗ LinearMap.proj w
  let c : Q →ₗ[R] T := LinearMap.pi fun i => LinearMap.pi fun w =>
    (Submodule.liftQ (Ideal.span {e w.val}) (Ideal.span {x i.val}).mkQ (hle i w)) ∘ₗ
      LinearMap.proj w.val
  have ha : ∀ u w, a u w = e w * u w := fun _ _ => rfl
  have hb : ∀ u w, b u w = Ideal.Quotient.mk (Ideal.span {e w}) (u w) := fun _ _ => rfl
  have hc : ∀ u i w, c (b u) i w = Ideal.Quotient.mk (Ideal.span {x i.val}) (u w.val) :=
    fun _ _ _ => rfl
  have bsurj : Function.Surjective b := fun q => by
    choose u hu using fun w => Ideal.Quotient.mk_surjective (q w)
    exact ⟨u, funext fun w => (hb u w).trans (hu w)⟩
  refine ⟨a, b, c, ha, hb, hc, ?_, ?_, bsurj, ?_⟩
  · intro u u' huu
    funext w
    exact mul_left_cancel₀ (hne w) ((ha u w).symm.trans ((congrFun huu w).trans (ha u' w)))
  · intro y
    constructor
    · intro hy
      have : ∀ w, ∃ v, v * e w = y w := fun w =>
        Ideal.mem_span_singleton'.1
          (Ideal.Quotient.eq_zero_iff_mem.1 ((hb y w).symm.trans (congrFun hy w)))
      choose v hv using this
      exact ⟨v, funext fun w => (ha v w).trans ((mul_comm _ _).trans (hv w))⟩
    · rintro ⟨u, rfl⟩
      funext w
      exact (hb _ w).trans (Ideal.Quotient.eq_zero_iff_mem.2
        (Ideal.mem_span_singleton'.2 ⟨u w, (mul_comm _ _).trans (ha u w).symm⟩))
  · rw [injective_iff_map_eq_zero]
    intro q hq
    obtain ⟨u, rfl⟩ := bsurj q
    funext w
    refine (hb u w).trans (Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_span_singleton.2
      (hprod _ _ Finset.sdiff_subset fun i hi => ?_)))
    have hi' := Finset.mem_sdiff.1 hi
    have h0 := congrFun (congrFun hq ⟨i, hi'.1⟩) ⟨w, hi'.2⟩
    rw [hc] at h0
    exact Ideal.mem_span_singleton.1 (Ideal.Quotient.eq_zero_iff_mem.1 h0)
