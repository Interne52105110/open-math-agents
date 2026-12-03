import OMAStatements.S_mo_265361
import Mathlib

/-!
The right-hand set is a closed subspace containing every `eval (z n)`, which gives one inclusion.
For the other, a functional outside the closed span is separated from it by Hahn-Banach; the
separating functional vanishes on the span, and by reflexivity it is evaluation at some `a`,
which then is a common zero of the `eval (z n)` where the given functional does not vanish.
-/

theorem OMA.solution : type_of% @OMA.S_mo_265361.main := by
  intro A _ _ _ eval z hReflexive
  have hR : IsClosed {φ : StrongDual ℂ A | ∀ a : A, (∀ n, eval (z n) a = 0) → φ a = 0} := by
    have hEq : {φ : StrongDual ℂ A | ∀ a : A, (∀ n, eval (z n) a = 0) → φ a = 0} =
        ⋂ a : A, ⋂ (_ : ∀ n, eval (z n) a = 0), {φ : StrongDual ℂ A | φ a = 0} := by
      ext φ
      simp
    rw [hEq]
    exact isClosed_iInter fun a => isClosed_iInter fun _ =>
      isClosed_eq (f := fun φ : StrongDual ℂ A => φ a)
        (ContinuousLinearMap.apply ℂ ℂ a).continuous continuous_const
  let P : Submodule ℂ (StrongDual ℂ A) :=
    { carrier := {φ : StrongDual ℂ A | ∀ a : A, (∀ n, eval (z n) a = 0) → φ a = 0}
      add_mem' := fun {φ ψ} (hφ : ∀ a : A, (∀ n, eval (z n) a = 0) → φ a = 0)
          (hψ : ∀ a : A, (∀ n, eval (z n) a = 0) → ψ a = 0) a ha => by
        show (φ + ψ) a = 0
        rw [add_apply, hφ a ha, hψ a ha, add_zero]
      zero_mem' := fun _ _ => rfl
      smul_mem' := fun c φ (hφ : ∀ a : A, (∀ n, eval (z n) a = 0) → φ a = 0) a ha => by
        show (c • φ) a = 0
        rw [smul_apply, hφ a ha, smul_zero] }
  have hPc : IsClosed (P : Set (StrongDual ℂ A)) := hR
  have hle : (Submodule.span ℂ (Set.range (eval ∘ z))).topologicalClosure ≤ P := by
    refine Submodule.topologicalClosure_minimal _ (Submodule.span_le.mpr ?_) hPc
    rintro _ ⟨n, rfl⟩
    exact fun a ha => ha n
  apply Set.Subset.antisymm hle
  intro φ hφ
  by_contra hn
  have hconv : Convex ℝ (((Submodule.span ℂ (Set.range (eval ∘ z))).topologicalClosure :
      Submodule ℂ (StrongDual ℂ A)) : Set (StrongDual ℂ A)) :=
    (((Submodule.span ℂ (Set.range (eval ∘ z))).topologicalClosure).restrictScalars ℝ).convex
  obtain ⟨f, s, hs, hfs⟩ := RCLike.geometric_hahn_banach_closed_point (𝕜 := ℂ) hconv
    (Submodule.isClosed_topologicalClosure _) hn
  have h0 : 0 < s := by simpa using hs 0 (zero_mem _)
  have hW : ∀ w ∈ (Submodule.span ℂ (Set.range (eval ∘ z))).topologicalClosure, f w = 0 := by
    intro w hw
    by_contra hne
    have h1 := hs (((2 * (s : ℂ)) / f w) • w) (Submodule.smul_mem _ _ hw)
    rw [map_smul, smul_eq_mul] at h1
    have h2 : RCLike.re ((2 * (s : ℂ)) / f w * f w) = 2 * s := by
      rw [div_mul_cancel₀ _ hne]
      simp
    linarith
  obtain ⟨a, ha⟩ := hReflexive f
  have hfa : ∀ ψ : StrongDual ℂ A, f ψ = ψ a := fun ψ => by
    rw [← ha]
    rfl
  have hza : ∀ n, eval (z n) a = 0 := fun n => by
    rw [← hfa]
    exact hW _ (Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨n, rfl⟩))
  have hφa : φ a = 0 := hφ a hza
  have hfφ : f φ = 0 := by
    rw [hfa]
    exact hφa
  have h3 : RCLike.re (f φ) = 0 := by
    rw [hfφ]
    simp
  linarith
