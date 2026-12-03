import OMAStatements.S_arxiv_2009_14400
import Mathlib

/-!
An `H`-intertwiner `f` gives the coset map `gH ↦ σ g ∘ f ∘ ρ g⁻¹` (well defined by the
`H`-equivariance of `f`); conversely a coset map `F` gives the `H`-intertwiner `F (1H)`.
These two constructions are mutually inverse and linear.
-/

theorem OMA.solution : type_of% @OMA.S_arxiv_2009_14400.main := by
  intro R G V W _ _ _ _ _ _ H ρ σ
  have wd : ∀ (f : Representation.IntertwiningMap (ρ.comp H.subtype) (σ.comp H.subtype))
      (a b : G), a⁻¹ * b ∈ H →
      (σ a) ∘ₗ f.toLinearMap ∘ₗ ρ a⁻¹ = (σ b) ∘ₗ f.toLinearMap ∘ₗ ρ b⁻¹ := by
    intro f a b hab
    obtain ⟨h, rfl⟩ : ∃ h : H, b = a * h := ⟨⟨a⁻¹ * b, hab⟩, by simp⟩
    ext x
    have key : f (ρ (h : G) (ρ (h : G)⁻¹ (ρ a⁻¹ x))) = σ (h : G) (f (ρ (h : G)⁻¹ (ρ a⁻¹ x))) :=
      Representation.IntertwiningMap.isIntertwining _ _ f h _
    simp only [LinearMap.comp_apply, mul_inv_rev, map_mul, Module.End.mul_apply,
      Representation.IntertwiningMap.coe_toLinearMap]
    rw [← key, Representation.self_inv_apply]
  let Φ : Representation.IntertwiningMap (ρ.comp H.subtype) (σ.comp H.subtype) →
      (G ⧸ H → (V →ₗ[R] W)) := fun f q =>
    Quotient.liftOn' q (fun g => (σ g) ∘ₗ f.toLinearMap ∘ₗ ρ g⁻¹)
      (fun a b hab => wd f a b (QuotientGroup.leftRel_apply.mp hab))
  have hΦ : ∀ f g, Φ f (QuotientGroup.mk g) = (σ g) ∘ₗ f.toLinearMap ∘ₗ ρ g⁻¹ :=
    fun _ _ => rfl
  have memΦ : ∀ f, Φ f ∈ OMA.S_arxiv_2009_14400.CosetMaps H ρ σ := by
    intro f
    show ∀ (g t : G) (x : V),
      Φ f (QuotientGroup.mk (g * t)) (ρ g x) = σ g (Φ f (QuotientGroup.mk t) x)
    intro g t x
    rw [hΦ, hΦ]
    simp [mul_inv_rev, map_mul]
  have memΨ : ∀ F : OMA.S_arxiv_2009_14400.CosetMaps H ρ σ, ∀ (h : H) (x : V),
      F.1 (QuotientGroup.mk 1) (ρ h x) = σ h (F.1 (QuotientGroup.mk 1) x) := by
    intro F h x
    have h1 : F.1 (QuotientGroup.mk ((h : G) * 1)) (ρ h x) =
        σ h (F.1 (QuotientGroup.mk 1) x) := F.2 h 1 x
    have h2 : (QuotientGroup.mk ((h : G) * 1) : G ⧸ H) = QuotientGroup.mk 1 := by
      rw [mul_one, QuotientGroup.eq, mul_one]
      exact H.inv_mem h.2
    rw [h2] at h1
    exact h1
  refine ⟨{ toFun := fun f => ⟨Φ f, memΦ f⟩
            map_add' := ?_
            map_smul' := ?_
            invFun := fun F => ⟨F.1 (QuotientGroup.mk 1), fun h => by
              ext x
              exact memΨ F h x⟩
            left_inv := ?_
            right_inv := ?_ }, ?_⟩
  · intro f g
    apply Subtype.ext
    funext q
    obtain ⟨a, rfl⟩ := QuotientGroup.mk_surjective q
    show Φ (f + g) (QuotientGroup.mk a) = Φ f (QuotientGroup.mk a) + Φ g (QuotientGroup.mk a)
    rw [hΦ, hΦ, hΦ]
    ext x
    simp
  · intro c f
    apply Subtype.ext
    funext q
    obtain ⟨a, rfl⟩ := QuotientGroup.mk_surjective q
    show Φ (c • f) (QuotientGroup.mk a) = c • Φ f (QuotientGroup.mk a)
    rw [hΦ, hΦ]
    ext x
    simp
  · intro f
    ext x
    show Φ f (QuotientGroup.mk 1) x = f x
    rw [hΦ]
    simp
  · intro F
    apply Subtype.ext
    funext q
    obtain ⟨a, rfl⟩ := QuotientGroup.mk_surjective q
    ext x
    show σ a (F.1 (QuotientGroup.mk 1) (ρ a⁻¹ x)) = F.1 (QuotientGroup.mk a) x
    have h1 : F.1 (QuotientGroup.mk (a * 1)) (ρ a (ρ a⁻¹ x)) =
        σ a (F.1 (QuotientGroup.mk 1) (ρ a⁻¹ x)) := F.2 a 1 _
    rw [← h1, mul_one, Representation.self_inv_apply]
  · intro f x
    show Φ f (QuotientGroup.mk 1) x = f x
    rw [hΦ]
    simp
