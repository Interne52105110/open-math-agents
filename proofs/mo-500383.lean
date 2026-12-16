import OMAStatements.S_mo_500383
import Mathlib

/-!
Average the differential along the chord. Applied to the recorded unit
direction this gives the image chord divided by the original length.
The inverse average recovers the direction by density, even at collisions.
Normalize and use density again to lift the two inverse maps.
-/

open OMA.S_mo_500383 Set in
theorem OMA.solution : type_of% @OMA.S_mo_500383.main := by
  intro m n M a iso
  let E := EuclideanSpace ℝ (Fin m)
  let Z := SinhaCompact M (n+1)
  let U := ↥iso.U
  let B : Conf M (n+1) → Z := fun c => ⟨sinhaEmbed M _ c, subset_closure ⟨c,rfl⟩⟩
  have dense : DenseRange B :=
    ((denseRange_inclusion_iff (subset_closure (s := range (sinhaEmbed M (n+1))))).2
      subset_rfl).comp rangeFactorization_surjective.denseRange (continuous_inclusion subset_closure)
  let A (F : U → E → E) (u : U) (x y v : E) :=
    ∫ t in (0:ℝ)..1, fderiv ℝ (F u) (y + t • (x-y)) v
  have ac (F : U → E → E)
      (hd : Continuous fun p : U × E => fderiv ℝ (F p.1) p.2)
      (u : U × Z → U) (x y v : U × Z → E)
      (hu : Continuous u) (hx : Continuous x) (hy : Continuous y) (hv : Continuous v) :
      Continuous fun p => A F (u p) (x p) (y p) (v p) := by
    unfold A
    apply intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    unfold Function.uncurry
    exact (hd.comp ((hu.comp continuous_fst).prodMk
      ((hy.comp continuous_fst).add (continuous_snd.smul
        ((hx.sub hy).comp continuous_fst))))).clm_apply (hv.comp continuous_fst)
  have chord (F : U → E → E) (df : ∀ u x, DifferentiableAt ℝ (F u) x)
      (hd : Continuous fun p : U × E => fderiv ℝ (F p.1) p.2)
      (u : U) (x y : E) (r : ℝ) :
      A F u x y (r • (x-y)) = r • (F u x - F u y) := by
    unfold A
    simp only [map_smul, intervalIntegral.integral_smul]
    let l := fun t : ℝ => y + t • (x-y)
    have dl (t : ℝ) : HasDerivAt l (x-y) t := by
      simpa only [one_smul] using (((hasDerivAt_id' t).smul_const (x-y)).const_add y)
    have h : Continuous fun t => fderiv ℝ (F u) (l t) (x-y) :=
      (hd.comp (continuous_const.prodMk (show Continuous l by unfold l; fun_prop))).clm_apply
        continuous_const
    have e := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun t _ => (df u (l t)).hasFDerivAt.comp_hasDerivAt t (dl t))
      (h.intervalIntegrable 0 1)
    simpa [Function.comp_def, l] using congrArg (fun w : E => r • w) e
  let X (z : Z) (i : Fin (n+1)) : E := (z.val.1 i).val
  let V (z : Z) (p : PairIdx (n+1)) : E := (z.val.2 p).val
  have xc (i : Fin (n+1)) : Continuous fun z : Z => X z i :=
    continuous_subtype_val.comp ((continuous_apply i).comp continuous_subtype_val.fst)
  have vc (p : PairIdx (n+1)) : Continuous fun z : Z => V z p :=
    continuous_subtype_val.comp ((continuous_apply p).comp continuous_subtype_val.snd)
  let R (F : U → E → E) (u : U) (z : Z) (p : PairIdx (n+1)) :=
    A F u (X z p.val.1) (X z p.val.2) (V z p)
  have lift (F G : U → E → E)
      (cf : Continuous fun p : U × E => F p.1 p.2)
      (df : ∀ u x, DifferentiableAt ℝ (F u) x)
      (dg : ∀ u x, DifferentiableAt ℝ (G u) x)
      (hf : Continuous fun p : U × E => fderiv ℝ (F p.1) p.2)
      (hg : Continuous fun p : U × E => fderiv ℝ (G p.1) p.2)
      (gf : ∀ u x, G u (F u x) = x)
      (fm : ∀ u x, x ∈ M → F u x ∈ M) :
      ∃ L : U → Z → Z, Continuous (Function.uncurry L) ∧
        (∀ u z i, X (L u z) i = F u (X z i)) ∧
        ∀ u c, ∃ d, L u (B c) = B d := by
    have fc (i) : Continuous fun q : U × Z => F q.1 (X q.2 i) :=
      cf.comp (continuous_fst.prodMk ((xc i).comp continuous_snd))
    have rc (p) : Continuous fun q : U × Z => R F q.1 q.2 p :=
      ac F hf Prod.fst _ _ _ continuous_fst ((xc p.val.1).comp continuous_snd)
        ((xc p.val.2).comp continuous_snd) ((vc p).comp continuous_snd)
    have raw (u) (c) (p : PairIdx (n+1)) :
        R F u (B c) p = ‖X (B c) p.val.1 - X (B c) p.val.2‖⁻¹ •
          (F u (X (B c) p.val.1) - F u (X (B c) p.val.2)) :=
      chord F df hf u _ _ _
    have nz (u) (z) (p : PairIdx (n+1)) : R F u z p ≠ 0 := by
      let H := fun q : U × Z => A G q.1 (F q.1 (X q.2 p.val.1))
        (F q.1 (X q.2 p.val.2)) (R F q.1 q.2 p)
      have hc : Continuous H := ac G hg _ _ _ _ continuous_fst (fc _) (fc _) (rc p)
      have e : (fun w => H (u,w)) = fun w => V w p := by
        apply dense.equalizer (hc.comp (continuous_const.prodMk continuous_id)) (vc p)
        funext c
        change A G u (F u (X (B c) p.val.1)) (F u (X (B c) p.val.2)) (R F u (B c) p) = V (B c) p
        rw [raw, chord G dg hg, gf, gf]
        rfl
      intro h
      have k := congrFun e z
      change A G u _ _ (R F u z p) = V z p at k
      have hv : ‖V z p‖ = 1 := by
        simpa only [Metric.mem_sphere, dist_zero_right] using (z.val.2 p).property
      rw [← k, h] at hv
      simp [A] at hv
    let T := fun (q : U × Z) =>
      ((fun i => (⟨F q.1 (X q.2 i), fm _ _ (q.2.val.1 i).property⟩ : M)),
       fun p => (⟨‖R F q.1 q.2 p‖⁻¹ • R F q.1 q.2 p, by
         rw [Metric.mem_sphere, dist_zero_right, norm_smul, norm_inv, norm_norm]
         exact inv_mul_cancel₀ (norm_ne_zero_iff.mpr (nz _ _ _))⟩ : Sphere m))
    have tc : Continuous T := by
      apply Continuous.prodMk
      · exact continuous_pi fun i => (fc i).subtype_mk _
      · exact continuous_pi fun p =>
          (((rc p).norm.inv₀ (fun q => norm_ne_zero_iff.mpr (nz _ _ _))).smul
            (rc p)).subtype_mk _
    have agree (u) (c : Conf M (n+1)) : ∃ d, T (u,B c) = sinhaEmbed M _ d := by
      let d : Conf M (n+1) := ⟨fun i => ⟨F u (X (B c) i), fm _ _ (c.val i).property⟩, by
        intro i j e
        apply c.property
        apply Subtype.ext
        exact (show Function.LeftInverse (G u) (F u) from gf u).injective
          (congrArg Subtype.val e)⟩
      refine ⟨d, Prod.ext rfl ?_⟩
      funext p
      apply Subtype.ext
      let x := X (B c) p.val.1
      let y := X (B c) p.val.2
      have ne : x - y ≠ 0 := fun h => p.property (c.property (Subtype.ext (sub_eq_zero.mp h)))
      change ‖R F u (B c) p‖⁻¹ • R F u (B c) p =
        ‖F u x - F u y‖⁻¹ • (F u x - F u y)
      rw [raw, norm_smul, norm_inv, norm_norm, mul_inv_rev, inv_inv, smul_smul,
        mul_assoc, mul_inv_cancel₀ (norm_ne_zero_iff.mpr ne), mul_one]
    have tm (u : U) (z : Z) : T (u,z) ∈ closure (range (sinhaEmbed M (n+1))) := by
      refine dense.induction_on z (p := fun w => T (u,w) ∈ closure (range (sinhaEmbed M (n+1))))
        (show IsClosed ((fun w => T (u,w)) ⁻¹' closure (range (sinhaEmbed M (n+1)))) from
          isClosed_closure.preimage (tc.comp (continuous_const.prodMk continuous_id))) ?_
      intro c
      obtain ⟨d,hd⟩ := agree u c
      exact subset_closure ⟨d,hd.symm⟩
    refine ⟨fun u z => ⟨T (u,z), tm u z⟩, tc.subtype_mk _, fun _ _ _ => rfl, ?_⟩
    intro u c
    obtain ⟨d,hd⟩ := agree u c
    exact ⟨d, Subtype.ext hd⟩
  obtain ⟨L,lc,lx,lb⟩ := lift iso.φ iso.ψ iso.continuous_φ iso.diff_φ iso.diff_ψ
    iso.continuous_fderiv_φ iso.continuous_fderiv_ψ iso.ψ_φ iso.φ_mem
  obtain ⟨K,kc,kx,kb⟩ := lift iso.ψ iso.φ iso.continuous_ψ iso.diff_ψ iso.diff_φ
    iso.continuous_fderiv_ψ iso.continuous_fderiv_φ iso.φ_ψ iso.ψ_mem
  have uniq (H : Z → Z) (hc : Continuous H) (hx : ∀ z i, X (H z) i = X z i)
      (hb : ∀ c, ∃ d, H (B c) = B d) : H = id := by
    apply dense.equalizer hc continuous_id
    funext c
    obtain ⟨d,e⟩ := hb c
    have eq : d = c := by
      apply Subtype.ext
      funext i
      apply Subtype.ext
      change X (B d) i = X (B c) i
      rw [← e, hx]
    exact e.trans (congrArg B eq)
  have kl (u : U) : (fun z => K u (L u z)) = id := by
    apply uniq
    · exact kc.comp (continuous_const.prodMk (lc.comp (continuous_const.prodMk continuous_id)))
    · intro z i
      rw [kx, lx, iso.ψ_φ]
    · intro c
      obtain ⟨d,e⟩ := lb u c
      rw [e]
      exact kb u d
  have lk (u : U) : (fun z => L u (K u z)) = id := by
    apply uniq
    · exact lc.comp (continuous_const.prodMk (kc.comp (continuous_const.prodMk continuous_id)))
    · intro z i
      rw [lx, kx, iso.φ_ψ]
    · intro c
      obtain ⟨d,e⟩ := kb u c
      rw [e]
      exact lb u d
  let S := {z : Z // pr1 z = a}
  let W := {z : Z // pr1 z ∈ iso.U}
  let Y : W → U := fun w => ⟨pr1 w.val,w.property⟩
  have yc : Continuous Y :=
    (((continuous_apply (0 : Fin (n+1))).comp
      (continuous_subtype_val.comp continuous_subtype_val).fst)).subtype_mk _
  have base (u : U) (s : S) : pr1 (L u s.val) = u.val := by
    apply Subtype.ext
    change X (L u s.val) 0 = _
    rw [lx, show X s.val 0 = a.val from congrArg Subtype.val s.property, iso.φ_base]
  let f : U × S → W := fun q => ⟨L q.1 q.2.val, (base _ _).symm ▸ q.1.property⟩
  let g : W → U × S := fun w => (Y w, ⟨K (Y w) w.val, by
    apply Subtype.ext
    change X (K (Y w) w.val) 0 = _
    rw [kx, show X w.val 0 = iso.φ (Y w) a.val from (iso.φ_base (Y w)).symm,
      iso.ψ_φ]⟩)
  refine ⟨⟨⟨f,g,?_,?_⟩,?_,?_⟩, base⟩
  · intro q
    have e : Y (f q) = q.1 := Subtype.ext (base _ _)
    refine Prod.ext e (Subtype.ext ?_)
    change K (Y (f q)) (L q.1 q.2.val) = q.2.val
    rw [e]
    exact congrFun (kl q.1) _
  · intro w
    exact Subtype.ext (congrFun (lk (Y w)) w.val)
  · exact (lc.comp (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))).subtype_mk _
  · exact yc.prodMk ((kc.comp (yc.prodMk continuous_subtype_val)).subtype_mk _)
