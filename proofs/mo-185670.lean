import OMAStatements.S_mo_185670
import Mathlib

/-!
Disproof. The derivative terms cancel, so the claim says that the difference tensor
A = Γ₁ - Γ₂ satisfies A(Jv, Jw) = A(v, w). Counterexample on ℝ²: constant J (quarter turn),
constant dot product g, D = Γ₁ = 0 and Γ₂ x v w = v 0 • J w (both Hermitian), and
X = Y = the constant field e = (1, 0): the left side is 0 and the right side is -(J e).
-/

open OMA.S_mo_185670 in
open scoped ContDiff in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_185670.main) := by
  intro h
  have ext2 : ∀ a b : E 2, a 0 = b 0 → a 1 = b 1 → a = b := by
    intro a b h0 h1
    funext i
    fin_cases i
    exacts [h0, h1]
  obtain ⟨J₀, hJ0, hJ1⟩ : ∃ J₀ : E 2 →L[ℝ] E 2, (∀ v, J₀ v 0 = -(v 1)) ∧ ∀ v, J₀ v 1 = v 0 :=
    ⟨ContinuousLinearMap.pi ![-(ContinuousLinearMap.proj 1 : E 2 →L[ℝ] ℝ),
      ContinuousLinearMap.proj 0], fun _ => rfl, fun _ => rfl⟩
  obtain ⟨g₀, hg⟩ : ∃ g₀ : E 2 →L[ℝ] E 2 →L[ℝ] ℝ, ∀ v w, g₀ v w = v 0 * w 0 + v 1 * w 1 :=
    ⟨(ContinuousLinearMap.proj 0 : E 2 →L[ℝ] ℝ).smulRight (ContinuousLinearMap.proj 0 : E 2 →L[ℝ] ℝ)
      + (ContinuousLinearMap.proj 1 : E 2 →L[ℝ] ℝ).smulRight
        (ContinuousLinearMap.proj 1 : E 2 →L[ℝ] ℝ), fun _ _ => rfl⟩
  obtain ⟨G₂, hG⟩ : ∃ G₂ : E 2 →L[ℝ] E 2 →L[ℝ] E 2, ∀ v w, G₂ v w = v 0 • J₀ w :=
    ⟨(ContinuousLinearMap.proj 0 : E 2 →L[ℝ] ℝ).smulRight J₀, fun _ _ => rfl⟩
  obtain ⟨e, he0, he1⟩ : ∃ e : E 2, e 0 = 1 ∧ e 1 = 0 := ⟨![1, 0], rfl, rfl⟩
  have hd : ∀ X : E 2 → E 2, ContDiffOn ℝ ∞ X Set.univ → ∀ x, DifferentiableAt ℝ X x :=
    fun X hX x => (contDiffOn_univ.mp hX).differentiable (by simp) x
  have hJd : ∀ (Y : E 2 → E 2) (x : E 2), DifferentiableAt ℝ Y x →
      fderiv ℝ (fun y => J₀ (Y y)) x = J₀.comp (fderiv ℝ Y x) :=
    fun Y x hY => (J₀.hasFDerivAt.comp x hY.hasFDerivAt).fderiv
  have hgd : ∀ (Y Z : E 2 → E 2) (x : E 2), DifferentiableAt ℝ Y x → DifferentiableAt ℝ Z x →
      ∀ v, fderiv ℝ (fun y => g₀ (Y y) (Z y)) x v
        = g₀ (fderiv ℝ Y x v) (Z x) + g₀ (Y x) (fderiv ℝ Z x v) := by
    intro Y Z x hY hZ v
    rw [ContinuousLinearMap.fderiv_of_bilinear (B := g₀) hY hZ, add_apply, add_comm]
    rfl
  have hM0 : IsMetricConnection Set.univ (fun _ => g₀)
      (fun _ => (0 : E 2 →L[ℝ] E 2 →L[ℝ] E 2)) := by
    unfold IsMetricConnection
    refine ⟨contDiffOn_const, fun X Y Z _ hY hZ x _ => ?_⟩
    simp only [hgd Y Z x (hd Y hY x) (hd Z hZ x)]
    simp only [nabla, zero_apply, add_zero]
  have hM2 : IsMetricConnection Set.univ (fun _ => g₀) (fun _ => G₂) := by
    unfold IsMetricConnection
    refine ⟨contDiffOn_const, fun X Y Z _ hY hZ x _ => ?_⟩
    simp only [hgd Y Z x (hd Y hY x) (hd Z hZ x)]
    simp only [nabla, hg, Pi.add_apply, hG, Pi.smul_apply, smul_eq_mul, hJ0, hJ1]
    ring
  have hH0 : IsHermitianConnection Set.univ (fun _ => g₀) (fun _ => J₀)
      (fun _ => (0 : E 2 →L[ℝ] E 2 →L[ℝ] E 2)) := by
    unfold IsHermitianConnection
    refine ⟨hM0, fun X Y _ hY x _ => ?_⟩
    simp only [nabla, hJd Y x (hd Y hY x), ContinuousLinearMap.comp_apply, zero_apply, add_zero]
  have hH2 : IsHermitianConnection Set.univ (fun _ => g₀) (fun _ => J₀) (fun _ => G₂) := by
    unfold IsHermitianConnection
    refine ⟨hM2, fun X Y _ hY x _ => ?_⟩
    simp only [nabla, hJd Y x (hd Y hY x), ContinuousLinearMap.comp_apply, hG, map_add, map_smul]
  have hLC : IsLeviCivita Set.univ (fun _ => g₀) (fun _ => (0 : E 2 →L[ℝ] E 2 →L[ℝ] E 2)) := by
    unfold IsLeviCivita
    exact ⟨hM0, fun _ _ _ _ => rfl⟩
  have hAH : IsAlmostHermitian Set.univ (fun _ => g₀) (fun _ => J₀) := by
    refine ⟨contDiffOn_const, contDiffOn_const, ?_, ?_, ?_, ?_⟩
    · intro x _ v w
      simp only [hg]
      ring
    · intro x _ v hv
      simp only [hg]
      have h0 : v 0 ≠ 0 ∨ v 1 ≠ 0 := by
        by_contra hc
        rw [not_or, not_not, not_not] at hc
        exact hv (ext2 v 0 hc.1 hc.2)
      rcases h0 with h0 | h0
      · linarith [mul_self_pos.mpr h0, mul_self_nonneg (v 1)]
      · linarith [mul_self_pos.mpr h0, mul_self_nonneg (v 0)]
    · intro x _ v
      exact ext2 _ _ (by simp only [hJ0, hJ1, Pi.neg_apply]) (by simp only [hJ0, hJ1, Pi.neg_apply])
    · intro x _ v w
      simp only [hg, hJ0, hJ1]
      ring
  have key0 : ∀ V W : E 2, potential (fun _ => (0 : E 2 →L[ℝ] E 2 →L[ℝ] E 2))
      (fun _ => (0 : E 2 →L[ℝ] E 2 →L[ℝ] E 2)) (fun _ => V) (fun _ => W) 0 = 0 := by
    intro V W
    simp only [potential, nabla, fderiv_const_apply, zero_apply, zero_add, sub_zero]
  have key2 : ∀ V W : E 2, potential (fun _ => (0 : E 2 →L[ℝ] E 2 →L[ℝ] E 2))
      (fun _ => G₂) (fun _ => V) (fun _ => W) 0 = V 0 • J₀ W := by
    intro V W
    simp only [potential, nabla, fderiv_const_apply, zero_apply, zero_add, sub_zero, hG]
  have h1 := h 2 Set.univ isOpen_univ (fun _ => g₀) (fun _ => J₀) hAH (fun _ => 0) (fun _ => 0)
    (fun _ => G₂) hLC hH0 hH2 (fun _ => e) (fun _ => e) contDiffOn_const contDiffOn_const 0
    (Set.mem_univ _)
  simp only [key0, key2] at h1
  have h2 := congrFun h1 1
  simp only [Pi.sub_apply, Pi.zero_apply, Pi.smul_apply, smul_eq_mul, hJ0, hJ1, he0, he1] at h2
  norm_num at h2
