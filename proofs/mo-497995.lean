import OMAStatements.S_mo_497995
import Mathlib

/-!
On the standard circle use the coordinate metric and volume and take
both harmonic forms to be zero. The claimed determinant is empty,
so its value is one even though the zero form has value zero.
-/

open OMA.S_mo_497995 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_497995.main) := by
  intro H
  let L : Model 1 →L[ℝ] ℝ := EuclideanSpace.proj 0
  let g : Metric (torus 1) := fun _ => L.smulRight L
  let vol : Form (torus 1) 1 := fun _ =>
    ContinuousAlternatingMap.ofSubsingleton ℝ (Model 1) ℝ (0 : Fin 1) L
  have hg : IsRiemannian g := by
    refine ⟨fun _ u v => mul_comm (u 0) (v 0), ?_, fun _ _ _ => by dsimp only [g, torus]; exact contDiffOn_const⟩
    intro x v hv
    change 0 < v 0 * v 0
    apply mul_self_pos.mpr
    intro h
    apply hv
    ext i
    fin_cases i
    exact h
  have hv : IsMetricVolume g vol := by
    refine ⟨fun c => by
      change ContDiffOn ℝ (↑(⊤ : ℕ∞)) (fun _ : Model 1 => pull (torus 1) vol c 0) Set.univ
      exact contDiffOn_const, ?_, ?_⟩
    · intro x h
      have e := congrArg (fun f : Model 1 [⋀^Fin 1]→L[ℝ] ℝ =>
        f (fun _ => WithLp.toLp 2 (fun _ => (1 : ℝ)))) h
      exact one_ne_zero (show (1 : ℝ) = 0 from e)
    · intro x v
      rw [Matrix.det_fin_one, sq]
      rfl
  have hd : IsHodgeDual (k := 0) g vol 0 0 := by
    intro x
    refine ⟨0, ?_, ?_⟩
    · intro v
      change (0 : ℝ) * v 0 = 0
      exact zero_mul _
    · intro v
      rfl
  have hc (p : ℕ) : OMA.S_mo_497995.IsClosed (0 : Form (torus 1) p) := by
    refine ⟨fun c => by
      change ContDiffOn ℝ (↑(⊤ : ℕ∞)) (fun _ : Model 1 => pull (torus 1) (0 : Form (torus 1) p) c 0) Set.univ
      exact contDiffOn_const, ?_⟩
    intro c x _
    unfold pull torus
    ext v
    simp [extDeriv, ContinuousAlternatingMap.alternatizeUncurryFin_apply]
  have ht : HasTorusCohomology (torus 1) :=
    ⟨fun _ => Equiv.refl _, fun _ _ _ _ => Iff.rfl, fun _ _ _ _ _ => Iff.rfl, fun _ => Iff.rfl⟩
  obtain ⟨β,hβ⟩ := H 0 .standardTorus ht g vol 0 0 hg hv hd (hc 1) (hc 0)
  have he := hβ (fun _ => 0) Fin.elim0
  rw [Matrix.det_isEmpty] at he
  exact zero_ne_one (show (0 : ℝ) = 1 from he)
