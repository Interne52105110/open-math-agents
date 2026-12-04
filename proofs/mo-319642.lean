import OMAStatements.S_mo_319642
import Mathlib

/-!
Bijective is injective and surjective, giving the first identity. Over a field, the dual map of
a linear map is injective iff the map is surjective, and the dual of `A - z • id` is
`A.dualMap - z • id`. A linear map fails to be injective iff it has a nonzero kernel element,
and `ω` lies in the kernel of `A.dualMap - z • id` iff `ω (A v) = z * ω v` for all `v`.
-/

theorem OMA.solution : type_of% @OMA.S_mo_319642.main := by
  intro V _ _ A σ σp σc
  have hT : ∀ (z : ℂ) (ω : Module.Dual ℂ V) (v : V),
      (A.dualMap - z • (LinearMap.id : Module.Dual ℂ V →ₗ[ℂ] Module.Dual ℂ V)) ω v =
        ω (A v) - z * ω v := fun _ _ _ => rfl
  have hdual : ∀ z : ℂ, (A - z • LinearMap.id).dualMap =
      A.dualMap - z • (LinearMap.id : Module.Dual ℂ V →ₗ[ℂ] Module.Dual ℂ V) :=
    fun z => LinearMap.ext fun ω => LinearMap.ext fun v => by
      rw [hT]
      show ω (A v - z • v) = _
      rw [map_sub, map_smul, smul_eq_mul]
  have h1 : σ = σp ∪ σc := by
    ext z
    change ¬ (Function.Injective ⇑(A - z • (LinearMap.id : V →ₗ[ℂ] V)) ∧
        Function.Surjective ⇑(A - z • (LinearMap.id : V →ₗ[ℂ] V))) ↔
      (¬ Function.Injective ⇑(A - z • (LinearMap.id : V →ₗ[ℂ] V)) ∨
        ¬ Function.Surjective ⇑(A - z • (LinearMap.id : V →ₗ[ℂ] V)))
    exact not_and_or
  have h2 : σc = {z | ¬ Function.Injective
      ⇑(A.dualMap - z • (LinearMap.id : Module.Dual ℂ V →ₗ[ℂ] Module.Dual ℂ V))} := by
    ext z
    change ¬ Function.Surjective ⇑(A - z • (LinearMap.id : V →ₗ[ℂ] V)) ↔
      ¬ Function.Injective
        ⇑(A.dualMap - z • (LinearMap.id : Module.Dual ℂ V →ₗ[ℂ] Module.Dual ℂ V))
    rw [← hdual, LinearMap.dualMap_injective_iff]
  refine ⟨h1, h2, ?_⟩
  rw [h2]
  ext z
  change ¬ Function.Injective
      ⇑(A.dualMap - z • (LinearMap.id : Module.Dual ℂ V →ₗ[ℂ] Module.Dual ℂ V)) ↔
    ∃ ω : Module.Dual ℂ V, ω ≠ 0 ∧ ∀ v, ω (A v) = z * ω v
  constructor
  · intro hni
    by_contra hcon
    apply hni
    rw [injective_iff_map_eq_zero]
    intro ω hω
    by_contra hω0
    refine hcon ⟨ω, hω0, fun v => ?_⟩
    have h := LinearMap.congr_fun hω v
    rw [hT, LinearMap.zero_apply, sub_eq_zero] at h
    exact h
  · rintro ⟨ω, hω0, hω⟩ hinj
    apply hω0
    apply hinj
    rw [map_zero]
    refine LinearMap.ext fun v => ?_
    rw [LinearMap.zero_apply, hT, hω v, sub_self]
