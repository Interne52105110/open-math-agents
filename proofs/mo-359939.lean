import OMAStatements.S_mo_359939
import Mathlib

/-!
Both disjuncts fail at `a = 0` because uniqueness fails: every constant function is harmonic,
and every constant `c` is exact, being `db` of `c * (x - i y)`. So `(0, 0)` and `(1, -1)` both
decompose `0`, and `0` and `1` are both harmonic representatives of `0`.
-/

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_359939.main) := by
  have hsm : ∀ c : ℂ, OMA.S_mo_359939.Smooth (fun _ => c) := fun c => contDiff_const
  have hdx0 : ∀ c : ℂ, OMA.S_mo_359939.dx (fun _ => c) = fun _ => 0 := by
    intro c
    funext p
    exact deriv_const _ _
  have hdy0 : ∀ c : ℂ, OMA.S_mo_359939.dy (fun _ => c) = fun _ => 0 := by
    intro c
    funext p
    exact deriv_const _ _
  have hharm : ∀ c : ℂ, OMA.S_mo_359939.Harm (fun _ => c) := by
    intro c
    refine ⟨hsm c, fun p => ?_⟩
    rw [hdx0, hdx0, hdy0, hdy0]
    simp
  have A : ContDiff ℝ ⊤ ((↑) : ℝ → ℂ) := Complex.ofRealCLM.contDiff
  have hex : ∀ (f : OMA.S_mo_359939.Coeff) (c : ℂ), (∀ p, f p = c) →
      OMA.S_mo_359939.ExactForm f := by
    intro f c hf
    refine ⟨fun p => c * ((p.1 : ℂ) - Complex.I * (p.2 : ℂ)), ?_, ?_⟩
    · exact contDiff_const.mul ((A.comp contDiff_fst).sub
        (contDiff_const.mul (A.comp contDiff_snd)))
    · funext p
      rw [hf p]
      have hdx : OMA.S_mo_359939.dx (fun p => c * ((p.1 : ℂ) - Complex.I * (p.2 : ℂ))) p = c := by
        show deriv (fun t : ℝ => c * ((t : ℂ) - Complex.I * (p.2 : ℂ))) p.1 = c
        exact ((((hasDerivAt_id p.1).ofReal_comp).sub_const (Complex.I * (p.2 : ℂ))).const_mul
          c).deriv.trans (by simp)
      have hdy : OMA.S_mo_359939.dy (fun p => c * ((p.1 : ℂ) - Complex.I * (p.2 : ℂ))) p
          = -(c * Complex.I) := by
        show deriv (fun t : ℝ => c * ((p.1 : ℂ) - Complex.I * (t : ℂ))) p.2 = -(c * Complex.I)
        exact (((((hasDerivAt_id p.2).ofReal_comp).const_mul Complex.I).const_sub
          (p.1 : ℂ)).const_mul c).deriv.trans (by simp)
      show (OMA.S_mo_359939.dx _ p + Complex.I * OMA.S_mo_359939.dy _ p) / 2 = c
      rw [hdx, hdy]
      linear_combination (-c / 2) * Complex.I_mul_I
  intro H
  rcases H with H | H
  · obtain ⟨eh, _, huniq⟩ := H (fun _ => 0) (hsm 0)
    have h1 := huniq ((fun _ => 0), (fun _ => 0))
      ⟨hex _ 0 (fun _ => rfl), hharm 0, by funext p; simp⟩
    have h2 := huniq ((fun _ => 1), (fun _ => -1))
      ⟨hex _ 1 (fun _ => rfl), hharm (-1), by funext p; simp⟩
    have := congrArg (fun q : OMA.S_mo_359939.Coeff × OMA.S_mo_359939.Coeff => q.1 (0, 0))
      (h1.trans h2.symm)
    simp at this
  · obtain ⟨h, _, huniq⟩ := H (fun _ => 0) (hsm 0)
    have h1 := huniq (fun _ => 0) ⟨hharm 0, hex _ 0 (fun _ => by simp)⟩
    have h2 := huniq (fun _ => 1) ⟨hharm 1, hex _ (-1) (fun _ => by simp)⟩
    have := congrFun (h1.trans h2.symm) (0, 0)
    simp at this
