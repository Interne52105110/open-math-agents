import OMAStatements.S_mo_309385
import Mathlib

/-!
Use unit secants to test the limiting flux derivative. The primitive of the
reaction plus kinetic energy has derivative equal to relative speed times
squared slope. Compare the resulting signs with the logistic solution.
-/

open Filter Topology OMA.S_mo_309385 in
theorem OMA.solution : type_of% @OMA.S_mo_309385.main := by
  have adjust {g : ℝ → ℝ} {x a b : ℝ} (h : HasDerivAt g a x) (e : b = a) :
      HasDerivAt g b x := e.symm ▸ h
  have vanish (l : Filter ℝ) [l.NeBot] (hl : l = atBot ∨ l = atTop)
      (g w : ℝ → ℝ) (b : ℝ) (dg : ∀ x, HasDerivAt g (w x) x)
      (hg : Tendsto g l (𝓝 0)) (hw : Tendsto w l (𝓝 b)) : b = 0 := by
    have hc : Continuous g := continuous_iff_continuousAt.mpr fun x => (dg x).continuousAt
    have h (x : ℝ) := exists_hasDerivAt_eq_slope g w (show x < x + 1 by linarith)
      hc.continuousOn (fun y _ => dg y)
    choose t ht he using h
    have hs : Tendsto (fun x : ℝ => x + 1) l l := by
      rcases hl with rfl | rfl
      · exact tendsto_atBot_add_const_right atBot 1 tendsto_id
      · exact tendsto_atTop_add_const_right atTop 1 tendsto_id
    have ht' : Tendsto t l l := by
      rcases hl with rfl | rfl
      · exact tendsto_atBot_mono (fun x => (ht x).2.le) hs
      · exact tendsto_atTop_mono (fun x => (ht x).1.le) tendsto_id
    have he' : w ∘ t = fun x => g (x + 1) - g x := by
      funext x
      simp [Function.comp, he]
    apply tendsto_nhds_unique (hw.comp ht')
    rw [he']
    simpa using (hg.comp hs).sub hg
  constructor
  · intro n C D R c L H u v w hC hD hR h
    obtain ⟨_, dw, eq, uL, uH, vL, vH⟩ := h
    have aux (l : Filter ℝ) [l.NeBot] (hl : l = atBot ∨ l = atTop)
        (a : Fin n → ℝ) (hu : Tendsto u l (𝓝 a)) (hv : Tendsto v l (𝓝 0)) : R a = 0 := by
      have mv (B : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ) (hb : Continuous B) :
          Tendsto (fun x => (B (u x)).mulVec (v x)) l (𝓝 0) := by
        have hc : Continuous (fun p : (Fin n → ℝ) × (Fin n → ℝ) =>
            (B p.1).mulVec p.2) := (hb.comp continuous_fst).matrix_mulVec continuous_snd
        simpa [Function.comp_def] using (hc.tendsto (a, 0)).comp (hu.prodMk_nhds hv)
      have hw : Tendsto w l (𝓝 (-R a)) := by
        have e : w = fun x => -(R (u x)) - (c • v x + (C (u x)).mulVec (v x)) := by
          funext x
          rw [eq_sub_iff_add_eq, add_comm, eq_neg_iff_add_eq_zero]
          exact eq x
        rw [e]
        simpa using ((hR.tendsto a).comp hu).neg.sub ((hv.const_smul c).add (mv C hC))
      funext i
      have z := vanish l hl _ _ _ (fun x => hasDerivAt_pi.mp (dw x) i)
        (tendsto_pi_nhds.mp (mv D hD) i) (tendsto_pi_nhds.mp hw i)
      simpa using z
    exact ⟨aux _ (.inl rfl) L uL vL, aux _ (.inr rfl) H uH vH⟩
  have scalar (κ d c : ℝ) (f : ℝ → ℝ) (L H : ℝ) (U V W : ℝ → ℝ)
      (hd : 0 < d) (hf : Continuous f) (hne : L ≠ H) (h : Front κ d c f L H U V W) :
      f L = 0 ∧ f H = 0 ∧
      (0 < c + κ ↔ 0 < ∫ s in L..H, f s) ∧
      (c + κ = 0 ↔ ∫ s in L..H, f s = 0) ∧
      (c + κ < 0 ↔ ∫ s in L..H, f s < 0) := by
    obtain ⟨du, dv, eq, ul, uh, vl, vh⟩ := h
    have aux (l : Filter ℝ) [l.NeBot] (hl : l = atBot ∨ l = atTop)
        (a : ℝ) (hu : Tendsto U l (𝓝 a)) (hv : Tendsto V l (𝓝 0)) : f a = 0 := by
      have hw : Tendsto W l (𝓝 (-f a / d)) := by
        have e : W = fun x => (c * V x + κ * V x - f (U x)) / d := by
          funext x
          rw [eq_div_iff hd.ne']
          linarith [eq x]
        rw [e]
        simpa using (((hv.const_mul c).add (hv.const_mul κ)).sub
          ((hf.tendsto a).comp hu)).div_const d
      have z := vanish l hl V W _ dv hv hw
      simpa [hd.ne'] using z
    refine ⟨aux _ (.inl rfl) L ul vl, aux _ (.inr rfl) H uh vh, ?_⟩
    let F := fun t => ∫ s in L..t, f s
    have df (x : ℝ) : HasDerivAt F (f x) x :=
      intervalIntegral.integral_hasDerivAt_right (hf.intervalIntegrable L x)
        hf.stronglyMeasurable.stronglyMeasurableAtFilter hf.continuousAt
    let E := fun x => F (U x) + d / 2 * V x ^ 2
    have de (x : ℝ) : HasDerivAt E ((c + κ) * V x ^ 2) x := by
      refine adjust (((df (U x)).comp x (du x)).add (((dv x).pow 2).const_mul (d / 2))) ?_
      norm_num
      linear_combination V x * eq x
    have el : Tendsto E atBot (𝓝 0) := by
      have q := (((df L).continuousAt.tendsto).comp ul).add ((vl.pow 2).const_mul (d / 2))
      simpa [F] using q
    have eh : Tendsto E atTop (𝓝 (F H)) := by
      simpa using (((df H).continuousAt.tendsto).comp uh).add ((vh.pow 2).const_mul (d / 2))
    have same (g : ℝ → ℝ) (a b : ℝ) (gl : Tendsto g atBot (𝓝 a))
        (gh : Tendsto g atTop (𝓝 b)) (gc : ∀ x y, g x = g y) : a = b := by
      have ge : g = fun _ => g 0 := funext fun x => gc x 0
      rw [ge] at gl gh
      exact (tendsto_nhds_unique gl tendsto_const_nhds).trans
        (tendsto_nhds_unique gh tendsto_const_nhds).symm
    change (0 < c + κ ↔ 0 < F H) ∧ (c + κ = 0 ↔ F H = 0) ∧ (c + κ < 0 ↔ F H < 0)
    by_cases hz : c + κ = 0
    · have z := same E _ _ el eh (is_const_of_deriv_eq_zero
        (fun x => (de x).differentiableAt) (fun x => by rw [(de x).deriv, hz, zero_mul]))
      simp [hz, ← z]
    let G := fun x => (c + κ) * E x
    have dg (x : ℝ) : HasDerivAt G ((c + κ) * ((c + κ) * V x ^ 2)) x :=
      (de x).const_mul _
    have mg : Monotone G := monotone_of_deriv_nonneg (fun x => (dg x).differentiableAt)
      (fun x => by rw [(dg x).deriv, ← mul_assoc, ← sq]; positivity)
    have bounds (x : ℝ) : 0 ≤ G x ∧ G x ≤ (c + κ) * F H := by
      constructor
      · simpa using le_of_tendsto (el.const_mul (c + κ))
          ((eventually_le_atBot x).mono fun _ h => mg h)
      · exact ge_of_tendsto (eh.const_mul (c + κ))
          ((eventually_ge_atTop x).mono fun _ h => mg h)
    have pos : 0 < (c + κ) * F H := by
      by_contra! hle
      have gz : G = fun _ => 0 := funext fun x =>
        le_antisymm ((bounds x).2.trans hle) (bounds x).1
      have vz (x : ℝ) : V x = 0 := by
        have z := (dg x).deriv
        rw [gz, deriv_const] at z
        simpa [hz] using z.symm
      exact hne (same U _ _ ul uh (is_const_of_deriv_eq_zero
        (fun x => (du x).differentiableAt) (fun x => (du x).deriv.trans (vz x))))
    rcases mul_pos_iff.mp pos with ⟨p,q⟩ | ⟨p,q⟩ <;> grind
  have wave (a κ : ℝ) : ∃ U V W,
      Front κ 1 (Real.sqrt 2 * (1/2 - a) - κ) (cubic a) 0 1 U V W := by
    let b := Real.sqrt 2 / 2
    have bp : 0 < b := by unfold b; positivity
    let U := fun x : ℝ => (1 + Real.exp (-b * x))⁻¹
    let V := fun x => b * U x * (1 - U x)
    let W := fun x => b * V x * (1 - 2 * U x)
    have du (x : ℝ) : HasDerivAt U (V x) x := by
      have hn : 1 + Real.exp (-b * x) ≠ 0 := by positivity
      have h := (((hasDerivAt_const_mul (x := x) (-b)).exp).const_add 1).inv hn
      refine adjust h ?_
      unfold V U
      field_simp
      ring
    have ul : Tendsto U atBot (𝓝 0) := by
      have ht : Tendsto (fun x : ℝ => -b * x) atBot atTop :=
        (tendsto_const_mul_atTop_of_neg (neg_lt_zero.mpr bp)).2 tendsto_id
      exact tendsto_inv_atTop_zero.comp
        (tendsto_atTop_add_const_left atBot 1 (Real.tendsto_exp_atTop.comp ht))
    have uh : Tendsto U atTop (𝓝 1) := by
      have ht : Tendsto (fun x : ℝ => -b * x) atTop atBot :=
        (tendsto_const_mul_atBot_of_neg (neg_lt_zero.mpr bp)).2 tendsto_id
      simpa [U, Function.comp_def] using (((Real.tendsto_exp_atBot.comp ht).const_add 1).inv₀ (by norm_num))
    refine ⟨U, V, W, du, ?_, ?_, ul, uh, ?_, ?_⟩
    · intro x
      refine adjust (((du x).const_mul b).mul ((du x).const_sub 1)) ?_
      unfold W V
      ring
    · intro x
      unfold W V cubic b
      linear_combination
        (U x * (1 - U x) * ((1/2 - a) / 2 - (1 - 2 * U x) / 4)) *
          Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
    · simpa using (ul.const_mul b).mul (ul.const_sub 1)
    · simpa using (uh.const_mul b).mul (uh.const_sub 1)
  refine ⟨scalar, wave, ?_⟩
  intro a κ
  obtain ⟨U, V, W, h⟩ := wave a κ
  have hf : Continuous (cubic a) := by unfold cubic; fun_prop
  have e := (scalar _ _ _ _ _ _ _ _ _ one_pos hf zero_ne_one h).2.2.1
  constructor
  · rintro ⟨c, u, v, w, hp, hw⟩
    have p := e.mpr ((scalar _ _ _ _ _ _ _ _ _ one_pos hf zero_ne_one hw).2.2.1.mp hp)
    rw [sub_add_cancel] at p
    exact sub_pos.mp (pos_of_mul_pos_right p (Real.sqrt_nonneg _))
  · intro ha
    refine ⟨_, U, V, W, ?_, h⟩
    rw [sub_add_cancel]
    exact mul_pos (by positivity) (sub_pos.mpr ha)
