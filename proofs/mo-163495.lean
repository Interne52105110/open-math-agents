import OMAStatements.S_mo_163495
import Mathlib

/-!
Scale an exponential barrier below the solution on the half ball.
A negative minimum of the difference in the outer shell would violate the test inequality.
The radial difference quotients then have a positive uniform lower bound.
-/

open OMA.S_mo_163495 Filter Topology in
theorem OMA.solution : type_of% @OMA.S_mo_163495.main := by
  intro n a u c d ha hu cu cc up ui test lim
  let X := EuclideanSpace ℝ (Fin n)
  have compact (r : ℝ) : IsCompact {x : X | ‖x‖ ≤ r} := by
    simpa [Metric.closedBall, dist_zero_right] using isCompact_closedBall (0 : X) r
  obtain ⟨b,_,hb⟩ := (compact 1).exists_isMaxOn ⟨a,ha.le⟩ cc.neg
  obtain ⟨p,hp,hm⟩ := (compact (1/2)).exists_isMinOn ⟨0,by simp⟩
    (cu.mono (fun x (hx : ‖x‖ ≤ 1/2) => show ‖x‖ ≤ 1 by linarith))
  change ‖p‖ ≤ 1/2 at hp
  have mp := ui p (by linarith)
  let A := |c b| + 2 * (n : ℝ) + 1
  have hA : 0 < A := by unfold A; positivity
  let ε := u p / Real.exp A
  have hε : 0 < ε := div_pos mp (Real.exp_pos _)
  let E := fun s : ℝ => Real.exp (A * (1-s))
  let F := fun s : ℝ => ε * (E s - 1)
  have bound (y : X) (hy : ‖y‖ ≤ 1) : F (‖y‖^2) ≤ u y := by
    obtain ⟨x,hx,hmin⟩ := (compact 1).exists_isMinOn ⟨y,hy⟩
      (cu.sub (show Continuous (fun z : X => F (‖z‖^2)) by unfold F E; fun_prop).continuousOn)
    change ‖x‖ ≤ 1 at hx
    let δ := u x - F (‖x‖^2)
    have hδ (z : X) (hz : ‖z‖ ≤ 1) : δ ≤ u z - F (‖z‖^2) := hmin hz
    suffices 0 ≤ δ from sub_nonneg.mp (this.trans (hδ y hy))
    by_contra! hneg
    have hu' : u x < ε * (E (‖x‖^2) - 1) := sub_neg.mp hneg
    have hlt : ‖x‖ < 1 := by
      apply lt_of_le_of_ne hx
      intro he
      simp [E,he] at hu'
      exact (up x hx).not_gt hu'
    have hhalf : 1/2 < ‖x‖ := by
      by_contra! hs
      have hh : u p ≤ u x := hm hs
      have he : E (‖x‖^2) ≤ Real.exp A := Real.exp_le_exp.mpr
        (by nlinarith [mul_nonneg hA.le (sq_nonneg ‖x‖)])
      have he' : ε * Real.exp A = u p := div_mul_cancel₀ _ (Real.exp_pos _).ne'
      nlinarith [mul_le_mul_of_nonneg_left he hε.le]
    have de (s : ℝ) : HasDerivAt E (E s * (-A)) s := by
      have h := (((hasDerivAt_id' s).const_sub 1).const_mul A).exp
      simpa [E] using h
    have ht := test x hlt (fun s => F s + δ) (fun s => ε * (E s * (-A)))
      (fun s => ε * (E s * (-A) * (-A)))
      (fun s => (((de s).sub_const 1).const_mul ε).add_const δ)
      (fun s => ((de s).mul_const (-A)).const_mul ε)
      (by unfold E; fun_prop) (fun z hz => by linarith [hδ z hz]) (by unfold δ; ring)
    have hc : -c x ≤ -c b := hb hx
    have hn : (0 : ℝ) ≤ n := by positivity
    have h1 : 1 ≤ A := by unfold A; linarith [abs_nonneg (c b)]
    have hk : |c b| < 4 * ‖x‖^2 * A^2 - 2 * n * A := by
      have h2 : 1 ≤ 4 * ‖x‖^2 := by nlinarith
      have h3 : A - 2*n = |c b| + 1 := by unfold A; ring
      nlinarith [mul_le_mul_of_nonneg_right h2 (sq_nonneg A),
        mul_le_mul_of_nonneg_right h1 (show 0 ≤ |c b| + 1 by positivity),
        congrArg (A * ·) h3]
    have h4 := mul_lt_mul_of_pos_right hk
      (mul_pos hε (show 0 < E (‖x‖^2) from Real.exp_pos _))
    have h5 := mul_le_mul_of_nonneg_right (hc.trans (neg_le_abs _)) (up x hx)
    have h6 := mul_le_mul_of_nonneg_left
      (show u x ≤ ε * E (‖x‖^2) by linarith) (abs_nonneg (c b))
    linarith only [ht,h4,h5,h6]
  apply lt_of_lt_of_le (mul_pos hε hA)
  apply ge_of_tendsto lim
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
    (gt_mem_nhds (show (0 : ℝ) < 1 by norm_num))] with t ht ht'
  change 0 < t at ht
  change t < 1 at ht'
  have he : ‖(1-t) • a‖ = 1-t := by
    rw [norm_smul,ha,mul_one,Real.norm_eq_abs,abs_of_pos (by linarith)]
  rw [hu,sub_zero,le_div_iff₀ ht]
  apply le_trans _ (bound _ (by rw [he]; linarith))
  rw [he,mul_assoc]
  apply mul_le_mul_of_nonneg_left _ hε.le
  unfold E
  have hh : t ≤ 1 - (1-t)^2 := by nlinarith
  linarith [mul_le_mul_of_nonneg_left hh hA.le, Real.add_one_le_exp (A*(1-(1-t)^2))]
