import OMAStatements.S_arxiv_1810_01526
import Mathlib

/-!
Pick a linear form g on V that kills every graded piece except C (1,1) and takes the value 1 at
h v x (a dual vector composed with the projection onto C (1,1)). Then
p w = g (h v w) • x + g (v w) • h x + g (h w) • v x + g w • h v x
lands in the span S, fixes x, h x, v x, h v x, commutes with h and v (using h² = v² = 0 and
h v = v h), and preserves the grading because each coefficient vanishes unless w has the degree
of the matching generator.
-/

theorem OMA.solution : type_of% @OMA.S_arxiv_1810_01526.main := by
  intro V _ _ C _ h v hh vv comm hGrade vGrade x hx hvx0 S
  have hx10 : h x ∈ C (1, 0) := by simpa using hGrade (0, 0) x hx
  have hx01 : v x ∈ C (0, 1) := by simpa using vGrade (0, 0) x hx
  have hx11 : h (v x) ∈ C (1, 1) := by simpa using hGrade (0, 1) (v x) hx01
  obtain ⟨g, g1, gz⟩ : ∃ g : V →ₗ[ZMod 2] ZMod 2, g (h (v x)) = 1 ∧
      ∀ j u, u ∈ C j → j ≠ (1, 1) → g u = 0 := by
    have hne : ¬ ∀ φ : Module.Dual (ZMod 2) V, φ (h (v x)) = 0 := fun H =>
      hvx0 ((Module.forall_dual_apply_eq_zero_iff (ZMod 2) _).mp H)
    obtain ⟨φ, hφ⟩ := not_forall.mp hne
    have two : ∀ a : ZMod 2, a ≠ 0 → a = 1 := by decide
    let π : V →ₗ[ZMod 2] V := (C (1, 1)).subtype ∘ₗ
      (DirectSum.component (ZMod 2) (ℤ × ℤ) (fun i => C i) (1, 1)) ∘ₗ
      (DirectSum.decomposeLinearEquiv C).toLinearMap
    have hπ : ∀ w, π w = (DirectSum.decompose C w (1, 1) : V) := fun w => rfl
    refine ⟨φ ∘ₗ π, ?_, fun j u hu hj => ?_⟩
    · rw [LinearMap.comp_apply, hπ, DirectSum.decompose_of_mem_same C hx11]
      exact two _ hφ
    · rw [LinearMap.comp_apply, hπ, DirectSum.decompose_of_mem_ne C hu hj, map_zero]
  have gx : g x = 0 := gz _ _ hx (by decide)
  have ghx : g (h x) = 0 := gz _ _ hx10 (by decide)
  have gvx : g (v x) = 0 := gz _ _ hx01 (by decide)
  obtain ⟨p, hp⟩ : ∃ p : V →ₗ[ZMod 2] V, ∀ w, p w = g (h (v w)) • x + g (v w) • h x +
      g (h w) • v x + g w • h (v x) :=
    ⟨(g ∘ₗ h ∘ₗ v).smulRight x + (g ∘ₗ v).smulRight (h x) + (g ∘ₗ h).smulRight (v x) +
      g.smulRight (h (v x)), fun w => rfl⟩
  have mS : ∀ y ∈ ({x, h x, v x, h (v x)} : Set V), y ∈ S := fun y hy => Submodule.subset_span hy
  refine ⟨p, fun w => ?_, fun w hw => ?_, fun w => ?_, fun w => ?_, fun i w hw => ?_⟩
  · rw [hp]
    exact add_mem (add_mem (add_mem (Submodule.smul_mem _ _ (mS _ (by simp)))
      (Submodule.smul_mem _ _ (mS _ (by simp)))) (Submodule.smul_mem _ _ (mS _ (by simp))))
      (Submodule.smul_mem _ _ (mS _ (by simp)))
  · induction hw using Submodule.span_induction with
    | mem y hy =>
      rcases hy with rfl | rfl | rfl | rfl
      · simp [hp, g1, gvx, ghx, gx]
      · simp [hp, ← comm, hh, g1, ghx]
      · simp [hp, vv, g1, gvx]
      · simp [hp, ← comm, hh, vv, g1]
    | zero => exact map_zero p
    | add a b _ _ ha hb => rw [map_add, ha, hb]
    | smul c a _ ha => rw [map_smul, ha]
  · simp [hp, ← comm, hh]
  · simp [hp, ← comm, vv]
  · obtain ⟨a, b⟩ := i
    have hhv : h (v w) ∈ C (a + 1, b + 1) := hGrade _ _ (vGrade _ _ hw)
    have hvw : v w ∈ C (a, b + 1) := vGrade _ _ hw
    have hhw : h w ∈ C (a + 1, b) := hGrade _ _ hw
    rw [hp]
    refine add_mem (add_mem (add_mem ?_ ?_) ?_) ?_
    · by_cases hab : (a, b) = (0, 0)
      · rw [hab]
        exact Submodule.smul_mem _ _ hx
      · rw [gz _ _ hhv (fun e => hab (by simp only [Prod.mk.injEq] at e ⊢; omega)), zero_smul]
        exact zero_mem _
    · by_cases hab : (a, b) = (1, 0)
      · rw [hab]
        exact Submodule.smul_mem _ _ hx10
      · rw [gz _ _ hvw (fun e => hab (by simp only [Prod.mk.injEq] at e ⊢; omega)), zero_smul]
        exact zero_mem _
    · by_cases hab : (a, b) = (0, 1)
      · rw [hab]
        exact Submodule.smul_mem _ _ hx01
      · rw [gz _ _ hhw (fun e => hab (by simp only [Prod.mk.injEq] at e ⊢; omega)), zero_smul]
        exact zero_mem _
    · by_cases hab : (a, b) = (1, 1)
      · rw [hab]
        exact Submodule.smul_mem _ _ hx11
      · rw [gz _ _ hw hab, zero_smul]
        exact zero_mem _
