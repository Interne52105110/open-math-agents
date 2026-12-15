import OMAStatements.S_mo_352243
import Mathlib

/-!
Use uniform continuity and convexity of balls on each face.
The path with coordinates h and t h, where h is t cos(π/t), has
unbounded coordinate ratio away from zero but misses every half-integer
ratio. A punctured finite complex is covered by finitely many convex sets.
-/

open OMA.S_mo_352243 Set in
theorem OMA.solution : type_of% @OMA.S_mo_352243.main := by
  classical
  constructor
  · intro E _ _ d D f U ε hD hU hε hf hmap
    obtain ⟨r, hr, hsub⟩ :=
      (hD.image_of_continuousOn hf).exists_thickening_subset_open hU hmap.image_subset
    have hp := lt_min hε hr
    obtain ⟨δ, hδ, hu⟩ := Metric.uniformContinuousOn_iff.mp
      (hD.uniformContinuousOn_of_continuous hf) _ hp
    refine ⟨δ, hδ, ?_⟩
    intro m v F S hv hmesh
    have vertex (s : Finset (Fin m)) (i : Fin m) (hi : i ∈ s) :
        Pi.single i 1 ∈ simplexOn s := by
      refine ⟨single_mem_stdSimplex ℝ i, fun j hj => Pi.single_eq_of_ne ?_ _⟩
      exact fun he => hj (he.symm ▸ hi)
    have ev (i : Fin m) (w : Fin m → E) : interpolate w (Pi.single i 1) = w i := by
      simp [interpolate, Pi.single_apply, ite_smul]
    have hull (s : Finset (Fin m)) (w : Fin m → E) :
        interpolate w '' simplexOn s = convexHull ℝ (w '' (s : Set (Fin m))) := by
      apply Subset.antisymm
      · rintro _ ⟨x, ⟨hx, hz⟩, rfl⟩
        unfold interpolate
        rw [← Finset.sum_subset (Finset.subset_univ s)
          (fun i _ hi => by rw [hz i hi, zero_smul])]
        apply (convex_convexHull ℝ _).sum_mem (fun i _ => hx.1 i)
        · exact (Finset.sum_subset (Finset.subset_univ s) (fun i _ hi => hz i hi)).trans hx.2
        · exact fun i hi => subset_convexHull ℝ _ ⟨i, hi, rfl⟩
      · apply convexHull_min
        · rintro _ ⟨i, hi, rfl⟩
          exact ⟨_, vertex s i hi, ev i w⟩
        have hc : Convex ℝ (simplexOn s) := by
          intro x hx y hy a b ha hb hab
          refine ⟨convex_stdSimplex ℝ _ hx.1 hy.1 ha hb hab, ?_⟩
          intro i hi
          simp [hx.2 i hi, hy.2 i hi]
        let L : (Fin m → ℝ) →ₗ[ℝ] E :=
          { toFun := interpolate w
            map_add' := by intros; simp [interpolate, add_smul, Finset.sum_add_distrib]
            map_smul' := by intros; simp [interpolate, Finset.smul_sum, mul_smul] }
        exact hc.linear_image L
    have cw : Continuous (interpolate (f ∘ v)) := by unfold interpolate; fun_prop
    have cv : Continuous (interpolate v) := by unfold interpolate; fun_prop
    refine ⟨cw, ?_, ?_, ?_, ?_⟩
    · simp only [S, image_iUnion, hull]
    · have hcomp : ContinuousOn (fun p : ℝ × (Fin m → ℝ) => f (interpolate v p.2))
          (Icc (0 : ℝ) 1 ×ˢ S) :=
        hf.comp (cv.comp continuous_snd).continuousOn (fun _ h => hv h.2)
      exact (continuous_const.sub continuous_fst).continuousOn.smul hcomp |>.add
        (continuous_fst.smul (cw.comp continuous_snd)).continuousOn
    · intro p h
      have hd := hv h.2
      obtain ⟨s, hs, hx⟩ := mem_iUnion₂.mp h.2
      let B := Metric.ball (f (interpolate v p.2)) (min ε r)
      have hb : interpolate (f ∘ v) p.2 ∈ B := by
        apply convexHull_min (s := (f ∘ v) '' (s : Set (Fin m))) _ (convex_ball _ _)
        · rw [← hull]
          exact ⟨_, hx, rfl⟩
        · rintro _ ⟨i, hi, rfl⟩
          have hvi := hv (mem_iUnion₂.mpr ⟨s, hs, vertex s i hi⟩)
          simp [interpolate, Pi.single_apply, ite_smul] at hvi
          exact hu _ hvi _ hd (hmesh s hs _ hx i hi)
      have hm : deform f v p ∈ B :=
        convex_ball _ _ (Metric.mem_ball_self hp) hb (sub_nonneg.mpr h.1.2) h.1.1
          (sub_add_cancel _ _)
      obtain ⟨he, ht⟩ := lt_min_iff.mp (Metric.mem_ball.mp hm)
      exact ⟨he, hsub (Metric.mem_thickening_iff.mpr ⟨_, ⟨_, hd, rfl⟩, ht⟩)⟩
    · intro x he t
      simp only [deform, ← he, ← add_smul, sub_add_cancel, one_smul]
  · let h : unitInterval → ℝ := fun t => t.val * Real.cos (t.val⁻¹ * Real.pi)
    have bound (t : unitInterval) : |h t| ≤ t.val := by
      unfold h
      rw [abs_mul, abs_of_nonneg t.property.1]
      exact mul_le_of_le_one_right t.property.1 (Real.abs_cos_le_one _)
    have h0 : h 0 = 0 := by simp [h]
    have hc : Continuous h := by
      refine continuous_iff_continuousAt.mpr fun t => ?_
      by_cases ht : t.val = 0
      · have et : t = 0 := Subtype.ext ht
        subst t
        apply Metric.continuousAt_iff.mpr
        intro ε hε
        refine ⟨ε, hε, fun {y} hy => ?_⟩
        rw [h0, Real.dist_eq, sub_zero]
        apply (bound y).trans_lt
        change dist y.val (0 : ℝ) < ε at hy
        rwa [Real.dist_eq, sub_zero, abs_of_nonneg y.property.1] at hy
      · unfold h
        fun_prop (disch := exact ht)
    let σ : C(unitInterval, ℝ × ℝ) := ⟨fun t => (h t, t.val * h t),
      hc.prodMk (continuous_subtype_val.mul hc)⟩
    have z : σ 0 = (0, 0) := by change (h 0, _ * h 0) = _; simp [h0]
    refine ⟨σ, ?_, ?_, ?_⟩
    · rw [z]
      intro he
      have hh := congrArg Prod.fst he
      change 0 = h 1 at hh
      simp [h] at hh
    · rintro _ ⟨t, rfl⟩
      left
      rw [z, Metric.mem_ball, Prod.dist_eq, Real.dist_eq, Real.dist_eq]
      change max |h t - 0| |t.val * h t - 0| < 2
      rw [sub_zero, sub_zero]
      have ht := (bound t).trans t.property.2
      have htwo : (1 : ℝ) < 2 := by norm_num
      refine max_lt (ht.trans_lt htwo) ?_
      rw [abs_mul, abs_of_nonneg t.property.1]
      exact (mul_le_of_le_one_right t.property.1 ht).trans_lt (t.property.2.trans_lt htwo)
    rintro ⟨m, K, hK, ⟨e⟩⟩
    let P (t : unitInterval) : range σ := ⟨σ t, t, rfl⟩
    let a := e (P 0)
    let u (n : ℕ) : unitInterval :=
      ⟨((↑(n+1 : ℕ) : ℝ))⁻¹, inv_nonneg.mpr (by positivity),
        inv_le_one_of_one_le₀ (by simp)⟩
    have hn (n : ℕ) : h (u n) ≠ 0 := by
      simp only [h, u, inv_inv, Real.cos_nat_mul_pi]
      exact mul_ne_zero (inv_ne_zero (by positivity)) (pow_ne_zero _ (by norm_num))
    let x (n : ℕ) := e (P (u n))
    have xn (n : ℕ) : (x n).val ≠ a.val := by
      intro he
      have he' : P (u n) = P 0 := e.injective (Subtype.ext he)
      exact hn n ((congrArg (fun p : range σ => p.val.1) he').trans h0)
    let _ : Finite K.faces := hK
    let C (c : K.faces × Fin m × Bool) : Set (Fin m → ℝ) :=
      convexHull ℝ (c.1.val : Set (Fin m → ℝ)) ∩
        (if c.2.2 then {y | y c.2.1 < a.val c.2.1} else {y | a.val c.2.1 < y c.2.1})
    have cover (n : ℕ) : ∃ c, (x n).val ∈ C c := by
      obtain ⟨s, hs, hx⟩ := Geometry.SimplicialComplex.mem_space_iff.mp (x n).property
      obtain ⟨i, hi⟩ := Function.ne_iff.mp (xn n)
      rcases lt_or_gt_of_ne hi with hi | hi
      · exact ⟨(⟨s, hs⟩, i, true), hx, hi⟩
      · exact ⟨(⟨s, hs⟩, i, false), hx, hi⟩
    choose color hcolor using cover
    obtain ⟨i, j, hij, heq⟩ := Finite.exists_ne_map_eq_of_infinite color
    obtain ⟨l, k, hlk, he⟩ : ∃ l k, l < k ∧ color l = color k := by
      rcases lt_or_gt_of_ne hij with h' | h'
      · exact ⟨i, j, h', heq⟩
      · exact ⟨j, i, h', heq.symm⟩
    let c := color l
    have cc : Convex ℝ (C c) := by
      apply (convex_convexHull ℝ _).inter
      have lin : IsLinearMap ℝ (fun y : Fin m → ℝ => y c.2.1) :=
        (LinearMap.proj c.2.1).isLinear
      split
      · exact convex_halfSpace_lt lin _
      · exact convex_halfSpace_gt lin _
    have : PreconnectedSpace (C c) := isPreconnected_iff_preconnectedSpace.mp cc.isPreconnected
    let incl : C c → K.space := fun y =>
      ⟨y.val, Geometry.SimplicialComplex.convexHull_subset_space c.1.property y.property.1⟩
    let g : C c → ℝ × ℝ := fun y => (e.symm (incl y)).val
    have cg : Continuous g := by
      have ci : Continuous incl := continuous_subtype_val.subtype_mk _
      exact continuous_subtype_val.comp (e.symm.continuous.comp ci)
    have nz (y : C c) : (g y).2 ≠ 0 := by
      intro hy
      obtain ⟨t, ht⟩ := (e.symm (incl y)).property
      change σ t = g y at ht
      rw [← ht] at hy
      change t.val * h t = 0 at hy
      have ht0 : h t = 0 := by
        rcases mul_eq_zero.mp hy with ht' | ht'
        · exact (congrArg h (show t = 0 from Subtype.ext ht')).trans h0
        · exact ht'
      have eq : e.symm (incl y) = P 0 := by
        apply Subtype.ext
        change g y = σ 0
        rw [← ht, z]
        change (h t, t.val * h t) = _
        simp [ht0]
      have ey : y.val = a.val := congrArg Subtype.val (e.symm_apply_eq.mp eq)
      have hh := y.property.2
      rw [ey] at hh
      split at hh <;> exact lt_irrefl (a.val c.2.1) hh
    let R : C c → ℝ := fun y => (g y).1 / (g y).2
    have cr : Continuous R := cg.fst.div cg.snd nz
    have ratio (y : C c) (t : unitInterval) (ht : σ t = g y) : R y = t.val⁻¹ := by
      have hy := nz y
      rw [← ht] at hy
      unfold R
      rw [← ht]
      change h t / (t.val * h t) = _
      change t.val * h t ≠ 0 at hy
      simpa only [one_mul, one_div] using
        mul_div_mul_right (1 : ℝ) t.val (right_ne_zero_of_mul hy)
    have val (n : ℕ) (hn' : (x n).val ∈ C c) :
        R ⟨(x n).val, hn'⟩ = ↑(n+1 : ℕ) := by
      rw [ratio _ (u n)]
      · exact inv_inv _
      · change σ (u n) = (e.symm (e (P (u n)))).val
        rw [e.symm_apply_apply]
    have hk : (x k).val ∈ C c := by unfold c; rw [he]; exact hcolor k
    obtain ⟨y, hy⟩ := intermediate_value_univ ⟨_, hcolor l⟩ ⟨_, hk⟩ cr
      (show (↑(l+1 : ℕ) : ℝ) + 1/2 ∈ _ from by
        rw [val, val]
        have hle : (↑(l+1 : ℕ) : ℝ) + 1 ≤ ↑(k+1 : ℕ) := by exact_mod_cast Nat.succ_le_succ hlk
        constructor <;> linarith)
    obtain ⟨t, ht⟩ := (e.symm (incl y)).property
    change σ t = g y at ht
    rw [ratio y t ht] at hy
    apply nz y
    rw [← ht]
    change t.val * h t = 0
    unfold h
    rw [hy, add_mul, show (1:ℝ) / 2 * Real.pi = Real.pi / 2 by ring,
      Real.cos_add_pi_div_two, Real.sin_nat_mul_pi]
    simp
