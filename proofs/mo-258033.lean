import OMAStatements.S_mo_258033
import Mathlib

/-!
(1) The linear lift v ↦ (p ↦ -v.2 * p.1 + v.1 * p.2) is Hamiltonian.
(2) Any Hamiltonian lift has bracket 1 between the lifts of (1,0) and (0,1).
(3) b ↦ (p ↦ -b * p.1) is a Hamiltonian lift with vanishing brackets.
(4) An invariant lift of (0,1) would give t ↦ f (t,0) + t with zero derivative,
so f (1,0) + 1 = f (0,0), contradicting periodicity f (1,0) = f (0,0).
-/

theorem OMA.solution : type_of% @OMA.S_mo_258033.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · refine ⟨{ toFun := fun v p => -v.2 * p.1 + v.1 * p.2, map_add' := ?_, map_smul' := ?_ }, ?_⟩
    · intro v w
      funext p
      show -(v + w).2 * p.1 + (v + w).1 * p.2 = (-v.2 * p.1 + v.1 * p.2) + (-w.2 * p.1 + w.1 * p.2)
      simp only [Prod.fst_add, Prod.snd_add]
      ring
    · intro c v
      funext p
      show -(c • v).2 * p.1 + (c • v).1 * p.2 = c * (-v.2 * p.1 + v.1 * p.2)
      simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
      ring
    · intro v
      refine ⟨?_, fun p => ⟨?_, ?_⟩⟩
      · show ContDiff ℝ ⊤ (fun p : ℝ × ℝ => -v.2 * p.1 + v.1 * p.2)
        exact (contDiff_const.mul contDiff_fst).add (contDiff_const.mul contDiff_snd)
      · show deriv (fun t : ℝ => -v.2 * t + v.1 * p.2) p.1 = -v.2
        exact (((hasDerivAt_id' p.1).const_mul (-v.2)).add_const (v.1 * p.2)).deriv.trans (mul_one _)
      · show deriv (fun t : ℝ => -v.2 * p.1 + v.1 * t) p.2 = v.1
        exact (((hasDerivAt_id' p.2).const_mul v.1).const_add (-v.2 * p.1)).deriv.trans (mul_one _)
  · rintro ⟨L, hH, hb⟩
    have h := hb (1, 0) (0, 1) (0, 0)
    unfold OMA.S_mo_258033.bracket at h
    rw [((hH (1, 0)).2 (0, 0)).1, ((hH (1, 0)).2 (0, 0)).2, ((hH (0, 1)).2 (0, 0)).1,
      ((hH (0, 1)).2 (0, 0)).2] at h
    norm_num at h
  · let L : ℝ →ₗ[ℝ] (ℝ × ℝ → ℝ) :=
      { toFun := fun b p => -b * p.1
        map_add' := by
          intro b c
          funext p
          show -(b + c) * p.1 = -b * p.1 + -c * p.1
          ring
        map_smul' := by
          intro a b
          funext p
          show -(a * b) * p.1 = a * (-b * p.1)
          ring }
    have hH : ∀ b, OMA.S_mo_258033.Ham (0, b) (L b) := by
      intro b
      refine ⟨?_, fun p => ⟨?_, ?_⟩⟩
      · show ContDiff ℝ ⊤ (fun p : ℝ × ℝ => -b * p.1)
        exact contDiff_const.mul contDiff_fst
      · show deriv (fun t : ℝ => -b * t) p.1 = -b
        exact ((hasDerivAt_id' p.1).const_mul (-b)).deriv.trans (mul_one _)
      · show deriv (fun _ : ℝ => -b * p.1) p.2 = 0
        exact deriv_const _ _
    refine ⟨L, hH, fun b c p => ?_⟩
    unfold OMA.S_mo_258033.bracket
    rw [((hH b).2 p).1, ((hH b).2 p).2, ((hH c).2 p).1, ((hH c).2 p).2]
    simp
  · rintro ⟨L, hH, hper⟩
    obtain ⟨hf, hd⟩ := hH 1
    have h1 : L 1 (1, 0) = L 1 (0, 0) := by simpa using hper 1 1 0 (0, 0)
    have hdiff : Differentiable ℝ (fun t : ℝ => L 1 (t, 0)) :=
      (hf.differentiable (by simp)).comp (differentiable_id.prodMk (differentiable_const 0))
    have hd' : ∀ t : ℝ, deriv (fun s : ℝ => L 1 (s, 0)) t = -1 := fun t => (hd (t, 0)).1
    have hψd : ∀ x : ℝ, HasDerivAt (fun t : ℝ => L 1 (t, 0) + t) 0 x := by
      intro x
      have := (hdiff x).hasDerivAt.add (hasDerivAt_id' x)
      rwa [hd' x, neg_add_cancel] at this
    have h2 : L 1 (1, 0) + 1 = L 1 (0, 0) + 0 :=
      is_const_of_deriv_eq_zero (f := fun t : ℝ => L 1 (t, 0) + t)
        (fun x => (hψd x).differentiableAt) (fun x => (hψd x).deriv) 1 0
    linarith
