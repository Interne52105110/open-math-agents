import OMAStatements.S_mo_190833
import Mathlib

/-!
The map `single g t ↦ [diag g t]` kills both families of relations, so it descends to the left
quotient; the map `t ↦ [single 1 t]` kills the coinvariant relations, so it descends to the right
quotient. The two induced maps are mutually inverse: `diag 1 = id`, and
`single g t ≡ single 1 (diag g t)` by the outer relation with `g = 1 * g`.
-/

open OMA.S_mo_190833 in
theorem OMA.solution : type_of% @OMA.S_mo_190833.main := by
  intro G M N _ _ _ _ _ H a b
  have hmul : ∀ (g k : G) (t : T M N), diag a b (g * k) t = diag a b g (diag a b k t) := by
    intro g k t
    simp only [diag, map_mul, TensorProduct.map_mul, Module.End.mul_apply]
  have hone : ∀ t : T M N, diag a b 1 t = t := by
    intro t
    simp only [diag, map_one, TensorProduct.map_one, Module.End.one_apply]
  obtain ⟨Φ, hΦ⟩ : ∃ Φ : (G →₀ T M N) →ₗ[ℚ] T M N ⧸ RS H a b,
      ∀ g t, Φ (Finsupp.single g t) = (RS H a b).mkQ (diag a b g t) :=
    ⟨Finsupp.lsum ℚ fun g => (RS H a b).mkQ ∘ₗ diag a b g,
      fun g t => Finsupp.lsum_single ℚ _ g t⟩
  have hle : LS H a b ≤ LinearMap.ker Φ := by
    refine Submodule.span_le.mpr ?_
    rintro x (⟨h, g, t⟩ | ⟨g, k, t⟩)
    · rw [SetLike.mem_coe, LinearMap.mem_ker, map_sub, hΦ, hΦ, hmul, ← map_sub,
        Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
      exact Submodule.subset_span ⟨h, diag a b g t, rfl⟩
    · rw [SetLike.mem_coe, LinearMap.mem_ker, map_sub, hΦ, hΦ, hmul, sub_self]
  obtain ⟨Ψ, hΨ⟩ : ∃ Ψ : T M N →ₗ[ℚ] (G →₀ T M N) ⧸ LS H a b,
      ∀ t, Ψ t = (LS H a b).mkQ (Finsupp.single 1 t) :=
    ⟨(LS H a b).mkQ ∘ₗ Finsupp.lsingle 1, fun _ => rfl⟩
  have hle' : RS H a b ≤ LinearMap.ker Ψ := by
    refine Submodule.span_le.mpr ?_
    rintro x ⟨h, t, rfl⟩
    have h1 : Finsupp.single (h.val * 1) t - Finsupp.single 1 t ∈ LS H a b :=
      Submodule.subset_span (LRel.inner h 1 t)
    have h2 : Finsupp.single (1 * h.val) t - Finsupp.single 1 (diag a b h.val t) ∈ LS H a b :=
      Submodule.subset_span (LRel.outer 1 h.val t)
    rw [mul_one] at h1
    rw [one_mul] at h2
    rw [SetLike.mem_coe, LinearMap.mem_ker, map_sub, hΨ, hΨ, ← map_sub, Submodule.mkQ_apply,
      Submodule.Quotient.mk_eq_zero, ← sub_sub_sub_cancel_left (Finsupp.single 1 t)
        (Finsupp.single 1 (diag a b h.val t)) (Finsupp.single h.val t)]
    exact Submodule.sub_mem _ h1 h2
  obtain ⟨φ, hφ⟩ : ∃ φ : ((G →₀ T M N) ⧸ LS H a b) →ₗ[ℚ] T M N ⧸ RS H a b,
      ∀ x, φ ((LS H a b).mkQ x) = Φ x := ⟨(LS H a b).liftQ Φ hle, fun _ => rfl⟩
  obtain ⟨ψ, hψ⟩ : ∃ ψ : (T M N ⧸ RS H a b) →ₗ[ℚ] (G →₀ T M N) ⧸ LS H a b,
      ∀ t, ψ ((RS H a b).mkQ t) = Ψ t := ⟨(RS H a b).liftQ Ψ hle', fun _ => rfl⟩
  have h1 : φ ∘ₗ ψ = LinearMap.id := by
    refine Submodule.linearMap_qext _ (LinearMap.ext fun t => ?_)
    simp only [LinearMap.comp_apply, LinearMap.id_apply]
    rw [hψ, hΨ, hφ, hΦ, hone]
  have h2 : ψ ∘ₗ φ = LinearMap.id := by
    refine Submodule.linearMap_qext _ (Finsupp.lhom_ext fun g t => ?_)
    simp only [LinearMap.comp_apply, LinearMap.id_apply]
    rw [hφ, hΦ, hψ, hΨ]
    have h3 : Finsupp.single (1 * g) t - Finsupp.single 1 (diag a b g t) ∈ LS H a b :=
      Submodule.subset_span (LRel.outer 1 g t)
    rw [one_mul] at h3
    exact ((Submodule.Quotient.eq _).mpr h3).symm
  refine ⟨LinearEquiv.ofLinearMap φ ψ h1 h2, fun g t => ?_⟩
  rw [LinearEquiv.coe_ofLinearMap, hφ, hΦ]
