import OMAStatements.S_mo_296183
import Mathlib

/-!
The restriction `G` of `F` is quasi-coherent on `Spec R`, so `G ≅ Γ(G)~` (Mathlib's
`fromTildeΓ` is an isomorphism). It remains to write the finite reflexive module `M = Γ(G)` as a
kernel of a matrix. `M*` is finite (it embeds in the dual of a free module of finite rank over
the Noetherian ring `R`), so pick a surjection `π : Rⁿ → M*`; its kernel is spanned by finitely
many rows `r k`. The map `φ ↦ (φ (π eᵢ))ᵢ` identifies `M** ≅ M` with the vectors `x` such that
`∑ᵢ r k i * x i = 0` for all `k`.
-/

open AlgebraicGeometry CategoryTheory in
theorem OMA.solution : type_of% @OMA.S_mo_296183.main := by
  intro k _ R _ j _ F _ _ _
  have alg : ∀ (M : Type _) [AddCommGroup M] [Module R M] [Module.Finite R M]
      [Module.IsReflexive R M], ∃ (n m : ℕ) (A : Matrix (Fin m) (Fin n) R),
        Nonempty (M ≃ₗ[R] LinearMap.ker (Matrix.toLin' A)) := by
    intro M _ _ _ _
    obtain ⟨k0, p, hp⟩ := Module.Finite.exists_fin' R M
    have : Module.Finite R (Module.Dual R M) :=
      Module.Finite.of_injective p.dualMap (LinearMap.dualMap_injective_of_surjective hp)
    obtain ⟨n, π, hπ⟩ := Module.Finite.exists_fin' R (Module.Dual R M)
    obtain ⟨m, r, hr⟩ :=
      Submodule.fg_iff_exists_fin_generating_family.mp (IsNoetherian.noetherian (LinearMap.ker π))
    let e : Fin n → (Fin n → R) := fun i j => if i = j then 1 else 0
    let Φ : Module.Dual R (Module.Dual R M) →ₗ[R] (Fin n → R) :=
      LinearMap.pi fun i => LinearMap.applyₗ (π (e i))
    have hΦ : ∀ φ i, Φ φ i = φ (π (e i)) := fun _ _ => rfl
    have hsum : ∀ (φ : Module.Dual R (Module.Dual R M)) (y : Fin n → R),
        φ (π y) = ∑ i, y i * Φ φ i := by
      intro φ y
      calc φ (π y) = (φ ∘ₗ π) y := rfl
        _ = ∑ i, y i • (φ ∘ₗ π) (e i) := LinearMap.pi_apply_eq_sum_univ _ _
        _ = ∑ i, y i * Φ φ i := rfl
    have hinj : Function.Injective Φ := by
      rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
      intro φ hφ
      refine LinearMap.ext fun ψ => ?_
      obtain ⟨y, rfl⟩ := hπ ψ
      rw [hsum, hφ]
      simp
    have hrange : LinearMap.range Φ = LinearMap.ker (Matrix.toLin' (Matrix.of r)) := by
      ext x
      simp only [LinearMap.mem_range, LinearMap.mem_ker, Matrix.toLin'_apply]
      constructor
      · rintro ⟨φ, rfl⟩
        funext k
        have hk : r k ∈ LinearMap.ker π := by
          rw [← hr]
          exact Submodule.subset_span (Set.mem_range_self k)
        rw [LinearMap.mem_ker] at hk
        have := hsum φ (r k)
        rw [hk, map_zero] at this
        show ∑ i, r k i * Φ φ i = 0
        exact this.symm
      · intro hx
        let ℓ : (Fin n → R) →ₗ[R] R := Fintype.linearCombination R x
        have hℓ : ∀ y, ℓ y = ∑ i, y i * x i := fun _ => rfl
        have hle : LinearMap.ker π ≤ LinearMap.ker ℓ := by
          rw [← hr, Submodule.span_le]
          rintro _ ⟨k, rfl⟩
          rw [SetLike.mem_coe, LinearMap.mem_ker, hℓ]
          exact congrFun hx k
        refine ⟨(LinearMap.ker π).liftQ ℓ hle ∘ₗ
          (π.quotKerEquivOfSurjective hπ).symm.toLinearMap, ?_⟩
        funext i
        rw [hΦ]
        show (LinearMap.ker π).liftQ ℓ hle ((π.quotKerEquivOfSurjective hπ).symm (π (e i))) = x i
        have h1 : (π.quotKerEquivOfSurjective hπ).symm (π (e i)) =
            Submodule.Quotient.mk (e i) := by
          rw [LinearEquiv.symm_apply_eq]
          rfl
        rw [h1, Submodule.liftQ_apply, hℓ]
        simp [e]
    exact ⟨n, m, Matrix.of r, ⟨(Module.evalEquiv R M).trans
      ((LinearEquiv.ofInjective Φ hinj).trans (LinearEquiv.ofEq _ _ hrange))⟩⟩
  obtain ⟨n, m, A, ⟨e⟩⟩ := alg (OMA.S_mo_296183.affineSections (F.restrict j))
  exact ⟨n, m, A, ⟨(asIso (Scheme.Modules.fromTildeΓ (R := R) (F.restrict j))).symm ≪≫
    (tilde.functor R).mapIso e.toModuleIso⟩⟩
