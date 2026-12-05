import OMAStatements.S_mo_72124
import Mathlib

/-!
Take `n = 4`, a boustrophedon cycle `a` whose lift closes at the origin and a row snake `b`
whose lift ends at `(0,4)`. Both are Hamiltonian (checked by `decide`). The plane is simply
connected, so `trace 0 w` is homotopic rel endpoints to any other path with the same endpoints;
projecting gives the two homotopies. The meridian is not null-homotopic: projecting to the
second factor and lifting through the covering `ℝ → AddCircle 4`, the lifts of homotopic paths
from `0` have the same endpoint, but these endpoints are `4` and `0`.
-/

theorem OMA.solution : type_of% @OMA.S_mo_72124.main := by
  let a : List (ℤ × ℤ) := [(1,0),(2,0),(3,0),(3,1),(2,1),(1,1),(1,2),(2,2),(3,2),(3,3),(2,3),
    (1,3),(0,3),(0,2),(0,1),(0,0)]
  let b : List (ℤ × ℤ) := [(1,0),(2,0),(3,0),(3,1),(2,1),(1,1),(0,1),(0,2),(1,2),(2,2),(3,2),
    (3,3),(2,3),(1,3),(0,3),(0,4)]
  have hrel : ∀ (w : List (ℤ × ℤ))
      (q : Path (OMA.S_mo_72124.point 0) (OMA.S_mo_72124.point (OMA.S_mo_72124.endpoint 0 w))),
      (OMA.S_mo_72124.realize 4 w).HomotopicRel
        ((OMA.S_mo_72124.project 4).comp q.toContinuousMap) {0, 1} := by
    intro w q
    obtain ⟨F⟩ := SimplyConnectedSpace.paths_homotopic (OMA.S_mo_72124.trace 0 w) q
    exact ⟨F.compContinuousMap (OMA.S_mo_72124.project 4)⟩
  have ha_end : OMA.S_mo_72124.endpoint 0 a = 0 := by decide
  have hb_end : OMA.S_mo_72124.endpoint 0 b = (0, 4) := by decide
  have hp0 : OMA.S_mo_72124.point 0 = 0 := by simp [OMA.S_mo_72124.point]
  refine ⟨4, by norm_num, a, b, by decide +kernel, by decide +kernel, ?_, ?_, ?_⟩
  · have hq := hrel a ((Path.refl (OMA.S_mo_72124.point 0)).cast rfl
      (congrArg OMA.S_mo_72124.point ha_end))
    have he : (OMA.S_mo_72124.project 4).comp ((Path.refl (OMA.S_mo_72124.point 0)).cast rfl
        (congrArg OMA.S_mo_72124.point ha_end)).toContinuousMap = ContinuousMap.const _ 0 := by
      ext t
      · change ((((0 : ℤ × ℤ).1 : ℤ) : ℝ) : AddCircle ((4 : ℕ) : ℝ)) = 0
        simp
      · change ((((0 : ℤ × ℤ).2 : ℤ) : ℝ) : AddCircle ((4 : ℕ) : ℝ)) = 0
        simp
    rw [he] at hq
    exact hq
  · have hy : OMA.S_mo_72124.point (OMA.S_mo_72124.endpoint 0 b) = (0, ((4 : ℕ) : ℝ)) := by
      rw [hb_end]
      simp [OMA.S_mo_72124.point]
    exact hrel b ((Path.segment (0 : ℝ × ℝ) (0, ((4 : ℕ) : ℝ))).cast hp0 hy)
  · rintro ⟨F⟩
    let G := F.compContinuousMap
      (ContinuousMap.snd : C(OMA.S_mo_72124.Torus 4, AddCircle ((4 : ℕ) : ℝ)))
    have cov := AddCircle.isCoveringMap_coe ((4 : ℕ) : ℝ)
    let Γ₀ : C(unitInterval, ℝ) :=
      ContinuousMap.snd.comp (Path.segment (0 : ℝ × ℝ) (0, ((4 : ℕ) : ℝ))).toContinuousMap
    have hΓ0 : Γ₀ 0 = 0 := by simp [Γ₀]
    have hΓ1 : Γ₀ 1 = 4 := by simp [Γ₀]
    have h0 : (ContinuousMap.snd.comp (OMA.S_mo_72124.meridian 4)) 0
        = ((0 : ℝ) : AddCircle ((4 : ℕ) : ℝ)) := by
      rw [← hΓ0]
      rfl
    have h1 : (ContinuousMap.snd.comp
        (ContinuousMap.const unitInterval (0 : OMA.S_mo_72124.Torus 4))) 0
        = ((0 : ℝ) : AddCircle ((4 : ℕ) : ℝ)) := by simp
    have e0 : Γ₀ = cov.liftPath _ 0 h0 := (cov.eq_liftPath_iff' h0).mpr ⟨rfl, hΓ0⟩
    have e1 : ContinuousMap.const unitInterval (0 : ℝ) = cov.liftPath _ 0 h1 :=
      (cov.eq_liftPath_iff' h1).mpr ⟨by funext t; simp, rfl⟩
    have key := cov.liftPath_apply_one_eq_of_homotopicRel ⟨G⟩ 0 h0 h1
    rw [← e0, ← e1, hΓ1] at key
    norm_num at key
