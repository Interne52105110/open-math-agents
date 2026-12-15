import OMAStatements.S_mo_411941
import Mathlib

/-!
Coordinate reflections cancel the odd moments. The motion has constant acceleration
determined by the mass and inertia. Squared distance to the inverse rotated bottom
point controls height, with equality at contact only.
-/

open OMA.S_mo_411941 Set MeasureTheory in
theorem OMA.solution : type_of% @OMA.S_mo_411941.main := by
  intro b hb
  have cr : Continuous radialSq := by unfold radialSq; fun_prop
  have cc : Continuous (cylinderSq b) := by unfold cylinderSq; fun_prop
  have cl : IsClosed (body b) :=
    (isClosed_le cr continuous_const).inter (isClosed_le cc continuous_const)
  have cp : IsCompact (body b) := by
    apply (isCompact_Icc (a := fun _ : Fin 3 => (-1 : ℝ)) (b := fun _ => 1)).of_isClosed_subset cl
    intro p hp
    have h := hp.1
    unfold radialSq at h
    constructor <;> intro i <;> fin_cases i <;> simp <;>
      nlinarith [sq_nonneg (p 0), sq_nonneg (p 1), sq_nonneg (p 2)]
  have hi : (interior (body b)).Nonempty := by
    refine ⟨0, mem_interior_iff_mem_nhds.mpr ?_⟩
    exact Filter.mem_of_superset (Filter.inter_mem
      ((isOpen_lt cr (continuous_const (y := (1 : ℝ)))).mem_nhds (x := (0 : V))
        (by simp [radialSq]))
      ((isOpen_lt cc (continuous_const (y := (1 : ℝ)))).mem_nhds (x := (0 : V))
        (by simp [cylinderSq]))) (fun _ h => ⟨h.1.le, h.2.le⟩)
  refine ⟨cp, ?_, hi, ?_, ?_⟩
  · intro p hp q hq u v hu hv huv
    have sq (x y : ℝ) : (u*x + v*y)^2 ≤ u*x^2 + v*y^2 := by
      have e := mul_nonneg (mul_nonneg hu hv) (sq_nonneg (x-y))
      linear_combination e + (u*x^2 + v*y^2) * huv
    rcases hp with ⟨hp,hp'⟩
    rcases hq with ⟨hq,hq'⟩
    simp only [body, mem_ofPred_eq, radialSq, cylinderSq, Pi.add_apply, Pi.smul_apply,
      smul_eq_mul] at hp hp' hq hq' ⊢
    constructor
    · nlinarith only [sq (p 0) (q 0), sq (p 1) (q 1), sq (p 2) (q 2),
        mul_le_mul_of_nonneg_left hp hu, mul_le_mul_of_nonneg_left hq hv, huv]
    · rw [show b * (u*p 1 + v*q 1) = u*(b*p 1) + v*(b*q 1) by ring]
      nlinarith only [sq (p 0) (q 0), sq (b*p 1) (b*q 1),
        mul_le_mul_of_nonneg_left hp' hu, mul_le_mul_of_nonneg_left hq' hv, huv]
  · have e : b * b⁻¹ = 1 := mul_inv_cancel₀ (by linarith)
    have h : b⁻¹ ≤ 1/2 := by rw [← one_div, div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
    have h' : 0 < b⁻¹ := by positivity
    refine ⟨vec 0 b⁻¹ (1/2), ?_, ?_⟩
    · change (0 : ℝ)^2 + (b⁻¹)^2 + (1/2 : ℝ)^2 ≤ 1 ∧ (0 : ℝ)^2 + (b*b⁻¹)^2 ≤ 1
      rw [e]
      constructor
      · nlinarith
      · norm_num
    · intro hh
      have := hh.2
      change (Real.cos (Real.pi/2)*0 + Real.sin (Real.pi/2)*(1/2))^2 + (b*b⁻¹)^2 ≤ 1 at this
      norm_num [e] at this
  intro g n hg hn
  have odd (k : Fin 3) (f : V → ℝ)
      (hf : ∀ p : V, f (fun i => if i = k then -p i else p i) = -f p) :
      (∫ p in body b, f p) = 0 := by
    let r : V → V := fun p i => if i = k then -p i else p i
    have mp : MeasurePreserving r := by
      apply volume_preserving_pi (f := fun (i : Fin 3) (x : ℝ) => if i = k then -x else x)
      intro i
      by_cases h : i = k
      · simp only [h, ↓reduceIte]
        exact Measure.measurePreserving_neg _
      · simp only [h, ↓reduceIte]
        exact MeasurePreserving.id _
    have inv : Function.Involutive r := by
      intro p
      ext i
      by_cases h : i = k <;> simp [r,h]
    let E : V ≃ᵐ V := ⟨⟨r,r,inv,inv⟩,mp.measurable,mp.measurable⟩
    have eq := mp.integral_comp E.measurableEmbedding ((body b).indicator f)
    have he (p : V) : (body b).indicator f (r p) = -(body b).indicator f p := by
      have hs (i : Fin 3) : r p i ^ 2 = p i ^ 2 := by
        by_cases h : i = k <;> simp [r,h]
      have hr : r p ∈ body b ↔ p ∈ body b := by
        simp only [body, mem_ofPred_eq, radialSq, cylinderSq, mul_pow, hs]
      by_cases h : p ∈ body b
      · rw [indicator_of_mem (hr.mpr h), indicator_of_mem h]; exact hf p
      · rw [indicator_of_notMem (mt hr.mp h), indicator_of_notMem h, neg_zero]
    simp_rw [he, integral_neg, integral_indicator cl.measurableSet] at eq
    linarith
  refine ⟨⟨fun i => odd i (fun p => p i) (by simp),
    odd 0 (fun p => p 0 * p 1) (by simp),
    odd 2 (fun p => p 2 * p 1) (by simp)⟩, ?_⟩
  let m := mass (body b)
  let J := inertiaY (body b)
  have hm : 0 < m := ENNReal.toReal_pos
    (ne_of_gt (Measure.measure_pos_of_nonempty_interior volume hi)) cp.measure_lt_top.ne
  have hj : 0 ≤ J := integral_nonneg (fun _ => by positivity)
  let A := m * g / (m + J)
  have ha : 0 < A := by unfold A; positivity
  have he : A * (m + J) = m * g := div_mul_cancel₀ _ (by positivity)
  let x := fun t : ℝ => A/2*t^2
  let v := fun t : ℝ => A*t
  let c := fun t : ℝ => vec (Real.sin (x t)) 0 (-Real.cos (x t))
  have dx (t : ℝ) : HasDerivAt x (v t) t := by
    unfold x v
    apply ((hasDerivAt_pow 2 t).const_mul (A/2)).congr_deriv
    ring
  have dv (t : ℝ) : HasDerivAt v A t := by
    simpa [v] using (hasDerivAt_id' t).const_mul A
  refine ⟨x,x,v,v,fun _ => A,fun _ => A,c,-(J*A), |-(J*A)|/(m*n),
    by simp [x], by simp [x], by simp [v], by simp [v], ?_, by positivity, ?_, ?_⟩
  · intro s hs t _ h
    apply mul_lt_mul_of_pos_left _ (by positivity : 0 < A/2)
    exact pow_lt_pow_left₀ h hs (by decide)
  · change _ ≤ _ / (m*n) * (m*n)
    rw [div_mul_cancel₀ _ (by positivity)]
  intro t _
  have trig := Real.sin_sq_add_cos_sq (x t)
  have rot : rotateY (x t) (c t) = vec 0 0 (-1) := by
    ext i
    fin_cases i <;> simp [rotateY,c,vec] <;> nlinarith
  refine ⟨dx t,dx t,dv t,dv t, ?_, neg_neg _ |>.symm, ?_, rot, ?_, ?_, ?_⟩
  · change m*A = m*g + -(J*A)
    linarith
  · change Real.sin (x t)^2 + 0^2 + (-Real.cos (x t))^2 ≤ 1 ∧
      Real.sin (x t)^2 + (b*0)^2 ≤ 1
    constructor <;> nlinarith [sq_nonneg (Real.cos (x t))]
  · rw [place,rot]
    ext i
    fin_cases i <;> simp [vec]
  · intro p hp
    have h := hp.1
    unfold radialSq at h
    have d : (p 0 - Real.sin (x t))^2 + (p 1)^2 + (p 2 + Real.cos (x t))^2 ≤
        2 * place (x t) (x t) p 2 := by
      change _ ≤ 2 * (1 + (-Real.sin (x t)*p 0 + Real.cos (x t)*p 2))
      nlinarith
    have h₀ := sq_nonneg (p 0 - Real.sin (x t))
    have h₁ := sq_nonneg (p 1)
    have h₂ := sq_nonneg (p 2 + Real.cos (x t))
    refine ⟨by linarith, fun e => ?_, ?_⟩
    · ext i
      fin_cases i <;> simp [c,vec] <;> nlinarith
    · intro ep
      rw [ep, place,rot]
      change (1 : ℝ) + -1 = 0
      ring
  · intro i
    have ds := (dx t).sin
    have dc := (dx t).cos
    fin_cases i
    · apply ((dx t).add ((dc.mul_const (Real.sin (x t))).add
        (ds.mul_const (-Real.cos (x t))))).congr_deriv
      linear_combination -v t * trig
    · exact hasDerivAt_const t (0 + (0 : ℝ))
    · apply (((ds.neg.mul_const (Real.sin (x t))).add
        (dc.mul_const (-Real.cos (x t)))).const_add 1).congr_deriv
      ring
