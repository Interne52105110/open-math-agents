import OMAStatements.S_mo_35259
import Mathlib

/-!
Both invariance and preservation of the sum extend from the finite orbit by convexity.
-/

theorem OMA.solution : type_of% @OMA.S_mo_35259.main := by
  intro n w
  unfold OMA.S_mo_35259.permutohedron
  refine ⟨convexHull_nonempty_iff.mpr (Set.range_nonempty _),
    (Set.finite_range _).isCompact_convexHull ℝ, convex_convexHull _ _, ?_, ?_⟩
  · intro τ
    let S := Set.range fun σ : Equiv.Perm (Fin n) => w ∘ σ
    change convexHull ℝ S ⊆ {x | x ∘ τ ∈ convexHull ℝ S}
    apply convexHull_min
    · rintro _ ⟨σ, rfl⟩
      exact subset_convexHull ℝ S ⟨σ * τ, rfl⟩
    · intro x hx y hy a b ha hb hab
      exact convex_convexHull ℝ S hx hy ha hb hab
  · change convexHull ℝ _ ⊆ {x : Fin n → ℝ | ∑ i, x i = ∑ i, w i}
    apply convexHull_min
    · rintro _ ⟨σ, rfl⟩
      exact Equiv.sum_comp σ w
    · intro x hx y hy a b _ _ hab
      change ∑ i, x i = ∑ i, w i at hx
      change ∑ i, y i = ∑ i, w i at hy
      simp only [Set.mem_ofPred_eq, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
        Finset.sum_add_distrib, ← Finset.mul_sum, hx, hy, ← add_mul, hab, one_mul]
