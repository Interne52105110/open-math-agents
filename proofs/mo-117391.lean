import OMAStatements.S_mo_117391
import Mathlib

/-!
Flat metrics differing by a factor of four agree after pullback
by dilation by two. Every linear isometry preserves the original
flat form, contradicting even pointwise convergence at order zero.
-/

open OMA.S_mo_117391 Filter Set in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_117391.main) := by
  intro H
  let g (c : ℝ) (hc : 0 < c) : OMA.S_mo_117391.Metric 1 :=
    { form := fun _ => c • innerSL ℝ
      smooth := contDiff_const
      symmetric := by
        intro x u v
        change c * inner ℝ u v = c * inner ℝ v u
        rw [real_inner_comm]
      positive := by
        intro x u hu
        exact mul_pos hc (real_inner_self_pos.mpr hu) }
  let D (c : ℝ) (hc : 0 < c) : Connection (g c hc) :=
    { gamma := fun _ => 0
      smooth := contDiff_const
      torsionFree := by intros; rfl
      compatible := by intros; simp [g] }
  have lines (c : ℝ) (hc : 0 < c) (x v : E 1) :
      Geodesic (D c hc) (fun t => x + t • v) := by
    have hd : deriv (fun t : ℝ => x + t • v) = fun _ => v := by
      funext t
      simpa using (((hasDerivAt_id' t).smul_const v).const_add x).deriv
    exact ⟨by fun_prop, by rw [hd]; intro t; simp [D]⟩
  have complete (c : ℝ) (hc : 0 < c) : Complete (D c hc) := by
    intro x v
    refine ⟨_, lines c hc x v, by simp, ?_⟩
    simpa using (((hasDerivAt_id' (0 : ℝ)).smul_const v).const_add x).deriv
  have rot (c : ℝ) (hc : 0 < c) : Rotational (g c hc) := by
    intro A _ x u v
    exact congrArg (fun r : ℝ => c * r) (A.inner_map_map u v)
  let d := D 1 one_pos
  have flat (j : ℕ) (x : E 1) (v : Fin (j + 3) → E 1) : curvatureDeriv d j x v = 0 := by
    induction j generalizing x with
    | zero => simp [curvatureDeriv, curvature, d, D]
    | succ j ih => simp [curvatureDeriv, covDeriv, ih]
  have bd : UniformCurvatureBounds (fun _ => d) := by
    intro j
    refine ⟨0, le_rfl, ?_⟩
    intro k x v _
    dsimp only
    simp [flat]
  have inj : InjectivityAtLeast d 1 := by
    let B := {v : E 1 | (g 1 one_pos).form 0 v v < (1 : ℝ) ^ 2}
    have ho : IsOpen B := by
      unfold B
      exact isOpen_lt (by fun_prop) continuous_const
    refine ⟨id, ⟨ho, by rwa [image_id], contDiff_id.contDiffOn, id,
      contDiff_id.contDiffOn, fun _ _ => rfl, fun _ _ => rfl⟩, ?_⟩
    intro v _
    refine ⟨_, lines 1 one_pos 0 v, by simp, ?_, by simp⟩
    simpa using (((hasDerivAt_id' (0 : ℝ)).smul_const v).const_add (0 : E 1)).deriv
  let L : E 1 →L[ℝ] E 1 := (2 : ℝ) • ContinuousLinearMap.id ℝ _
  let I : E 1 →L[ℝ] E 1 := (2⁻¹ : ℝ) • ContinuousLinearMap.id ℝ _
  have li (x : E 1) : L (I x) = x := by simp [L, I, smul_smul]
  have il (x : E 1) : I (L x) = x := by simp [L, I, smul_smul]
  have lim : SmoothLimit (fun _ => g 1 one_pos) (g 4 (by norm_num)) := by
    refine ⟨fun _ => univ, fun _ => L, monotone_const, iUnion_const (ι := ℕ) _, ?_, ?_⟩
    · intro k
      refine ⟨mem_univ _, map_zero _, isOpen_univ, ?_, L.contDiff.contDiffOn, I,
        I.contDiff.contDiffOn, fun x _ => il x, fun x _ => li x⟩
      rw [image_univ, (show Function.Surjective L from fun x => ⟨I x, li x⟩).range_eq]
      exact isOpen_univ
    · intro m u v K _
      have eq : pullback (g 1 one_pos) L u v =
          fun x => (g 4 (by norm_num)).form x u v := by
        funext x
        unfold pullback
        rw [L.fderiv]
        change 1 * inner ℝ ((2 : ℝ) • u) ((2 : ℝ) • v) = 4 * inner ℝ u v
        rw [real_inner_smul_left, real_inner_smul_right]
        ring
      simp only [eq]
      intro s hs
      exact Eventually.of_forall fun _ _ _ => refl_mem_uniformity hs
  obtain ⟨σ, A, _, _, h⟩ := H 1 _ _ (fun _ => d) (D 4 (by norm_num))
    (fun _ => complete 1 one_pos) (complete 4 (by norm_num)) (fun _ => rot 1 one_pos) (rot 4 (by norm_num))
    bd ⟨1, one_pos, fun _ => inj⟩ lim
  obtain ⟨v, hv⟩ := exists_ne (0 : E 1)
  have he (k : ℕ) : pullback (g 1 one_pos) (A k) v v = fun _ => inner ℝ v v := by
    funext x
    unfold pullback
    rw [show fderiv ℝ (⇑(A k)) x = (A k).toContinuousLinearEquiv.toContinuousLinearMap from
      (A k).toContinuousLinearEquiv.toContinuousLinearMap.fderiv]
    change 1 * inner ℝ (A k v) (A k v) = _
    rw [one_mul, LinearIsometryEquiv.inner_map_map]
  have ht := (h 0 v v {0} isCompact_singleton).tendsto_at (mem_singleton _)
  simp only [Function.comp_apply, he] at ht
  have hh := tendsto_nhds_unique ht tendsto_const_nhds
  have hvv := congrArg (fun f : (E 1) [×0]→L[ℝ] ℝ => f 0) hh
  simp only [iteratedFDeriv_zero_apply] at hvv
  change 4 * inner ℝ v v = inner ℝ v v at hvv
  linarith [real_inner_self_pos.mpr hv]
