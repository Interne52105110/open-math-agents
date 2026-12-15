import OMAStatements.S_mo_483823
import Mathlib

/-!
Test with radial powers divided by the remaining linear factor.
For the converse differentiate a smooth family in the radius.
-/

open OMA.S_mo_483823 Filter Topology in
theorem OMA.solution : type_of% @OMA.S_mo_483823.main := by
  intro d n U
  let E := EuclideanSpace ℝ (Fin d)
  have unit (w : Sphere d) : ‖(w : E)‖ = 1 := by
    simp
  have nz (w : Sphere d) : (w : E) ≠ 0 :=
    norm_ne_zero_iff.mp (by rw [unit]; exact one_ne_zero)
  constructor
  · intro h k hk g hg
    let φ : E → ℝ := fun x => (‖x‖ - 1) ^ (k.val - 1) * radialExt g x / (‖x‖ + 1)
    have hs : ContDiffOn ℝ (⊤ : ℕ∞) φ {0}ᶜ := by
      have hn : ContDiffOn ℝ (⊤ : ℕ∞) (fun x : E => ‖x‖) {0}ᶜ :=
        contDiffOn_id.norm ℝ (fun _ hx => hx)
      exact (((hn.sub contDiffOn_const).pow _).mul hg).div (hn.add contDiffOn_const)
        (fun x _ => by change ‖x‖ + 1 ≠ 0; positivity)
    have jet (j : Fin (n+1)) :
        radialDerivOnSphere j.val (fun x => (‖x‖ ^ 2 - 1) * φ x) =
          (if j.val = k.val then (k.val.factorial : ℝ) else 0) • g := by
      funext w
      unfold radialDerivOnSphere
      have he : (fun r : ℝ => (‖r • (w : E)‖ ^ 2 - 1) * φ (r • (w : E))) =ᶠ[𝓝 1]
          (fun r => (r - 1) ^ k.val * g w) := by
        filter_upwards [lt_mem_nhds (show (0 : ℝ) < 1 by norm_num)] with r hr
        have hne := smul_ne_zero hr.ne' (nz w)
        have extg : radialExt g (r • (w : E)) = g w := by
          rw [radialExt, dif_neg hne]
          congr 1
          apply Subtype.ext
          simp [norm_smul, unit, Real.norm_of_nonneg hr.le, smul_smul, hr.ne']
        dsimp [φ]
        rw [extg, norm_smul, unit, Real.norm_of_nonneg hr.le, mul_one]
        have hp : (r - 1) ^ k.val = (r - 1) ^ (k.val - 1) * (r - 1) := by
          rw [← pow_succ, Nat.sub_add_cancel hk]
        rw [hp]
        field_simp
        ring
      rw [he.iteratedDeriv_eq j.val, iteratedDeriv_mul_const_field (fun r : ℝ => (r - 1) ^ k.val),
        iteratedDeriv_comp_sub_const (f := fun r : ℝ => r ^ k.val)]
      simp only [sub_self, iteratedDeriv_fun_pow_zero, Pi.smul_apply, smul_eq_mul]
      split <;> norm_num
    specialize h φ hs
    rw [Finset.sum_eq_single k] at h
    · rw [jet, if_pos rfl, map_smul, smul_eq_mul] at h
      exact (mul_eq_zero.mp h).resolve_left (by positivity)
    · intro j _ hj
      rw [jet, if_neg (mt Fin.ext hj), zero_smul, map_zero]
    · simp
  · intro h φ hs
    let ψ : E → ℝ := fun x => (‖x‖ ^ 2 - 1) * φ x
    have hc : ContDiffOn ℝ (⊤ : ℕ∞) ψ {0}ᶜ :=
      (((contDiffOn_id.norm ℝ (fun _ hx => hx)).pow 2).sub contDiffOn_const).mul hs
    apply Finset.sum_eq_zero
    intro k _
    by_cases hk : k.val = 0
    · have he : radialDerivOnSphere k.val ψ = 0 := by
        funext w
        simp [radialDerivOnSphere, hk, ψ, unit]
      exact (congrArg (U k) he).trans (map_zero _)
    apply h k (Nat.pos_of_ne_zero hk)
    let F : E → ℝ → ℝ := fun x r => ψ (r • (‖x‖⁻¹ • x))
    have aux (j : ℕ) (p : E × ℝ) (hx : p.1 ≠ 0) (hr : p.2 ≠ 0) :
        ContDiffAt ℝ (⊤ : ℕ∞) (fun z : E × ℝ => iteratedDeriv j (F z.1) z.2) p := by
      induction j generalizing p with
      | zero =>
        simp only [iteratedDeriv_zero]
        have hn := norm_ne_zero_iff.mpr hx
        exact (hc.contDiffAt (isOpen_compl_singleton.mem_nhds
          (smul_ne_zero hr (smul_ne_zero (inv_ne_zero hn) hx)))).comp p
          (contDiffAt_snd.smul (((contDiffAt_fst.norm ℝ hx).inv hn).smul contDiffAt_fst))
      | succ j ih =>
        simp only [iteratedDeriv_succ, deriv]
        have hf : ContDiffAt ℝ (⊤ : ℕ∞)
            (fun z : (E × ℝ) × ℝ => iteratedDeriv j (F z.1.1) z.2) (p, p.2) :=
          (ih p hx hr).comp (p, p.2) ((contDiffAt_fst.fst).prodMk contDiffAt_snd)
        exact (hf.fderiv contDiffAt_snd (by simp)).clm_apply contDiffAt_const
    intro x hx
    have ha := (aux k.val (x, 1) hx one_ne_zero).comp x
      (contDiffAt_id.prodMk (contDiffAt_const (c := (1 : ℝ))))
    apply ContDiffAt.contDiffWithinAt
    apply ha.congr_of_eventuallyEq
    filter_upwards [isOpen_compl_singleton.mem_nhds hx] with y hy
    change y ≠ 0 at hy
    unfold radialExt
    exact (dif_neg hy).trans rfl
