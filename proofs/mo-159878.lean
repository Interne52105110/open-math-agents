import OMAStatements.S_mo_159878
import Mathlib

/-!
Between reciprocal integers use a multiple of the heat polynomial t + x²/2.
At each switch set the entire slice to zero, and set both spatial endpoints
to zero. These minima have zero total derivative even at a discontinuity.
-/

open Filter Set Real in
open scoped Topology in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_159878.main) := by
  intro H
  let A (t : ℝ) : ℝ :=
    if 0 < t ∧ (⌊t⁻¹⌋₊ : ℝ) < t⁻¹ then (⌊t⁻¹⌋₊ : ℝ) else 0
  let u (t x : ℝ) := if x ∈ Ioo 0 π then A t * (t + x * x / 2) else 0
  have pos (t x : ℝ) : 0 ≤ u t x := by
    unfold u A
    split_ifs with _ h
    · exact mul_nonneg (Nat.cast_nonneg _) (add_nonneg h.1.le
        (div_nonneg (mul_self_nonneg x) (by norm_num)))
    · simp
    · exact le_rfl
  have minimum (f : ℝ → ℝ) (x : ℝ) (hx : f x = 0) (hf : ∀ y, 0 ≤ f y) :
      deriv f x = 0 := by
    apply IsLocalMin.deriv_eq_zero
    exact Eventually.of_forall fun y => hx.le.trans (hf y)
  have active (t : ℝ) (n : ℕ) (ht : 0 < t)
      (hl : (n : ℝ) < t⁻¹) (hu : t⁻¹ < (n : ℝ) + 1) : A t = n := by
    have he := (Nat.floor_eq_iff (inv_pos.mpr ht).le).mpr ⟨hl.le, hu⟩
    simp [A, he, ht, hl]
  have time (t x : ℝ) (ht : 0 < t) (hx : x ∈ Ioo 0 π) :
      deriv (fun s => u s x) t = A t := by
    by_cases h : (⌊t⁻¹⌋₊ : ℝ) < t⁻¹
    · let n := ⌊t⁻¹⌋₊
      have hu : t⁻¹ < (n : ℝ) + 1 := Nat.lt_floor_add_one _
      rw [active t n ht h hu]
      have hc : ContinuousAt (fun s : ℝ => s⁻¹) t := continuousAt_id.inv₀ ht.ne'
      have hd : HasDerivAt (fun s : ℝ => (n : ℝ) * (s + x * x / 2)) (n : ℝ) t := by
        simpa using ((hasDerivAt_id' t).add_const (x * x / 2)).const_mul (n : ℝ)
      apply HasDerivAt.deriv
      apply hd.congr_of_eventuallyEq
      filter_upwards [Ioi_mem_nhds ht, hc (Ioo_mem_nhds h hu)] with s hs hmem
      simp only [u, if_pos hx, active s n hs hmem.1 hmem.2]
    · have hz : A t = 0 := if_neg fun p => h p.2
      rw [hz]
      exact minimum _ _ (by simp [u, hz]) (fun s => pos s x)
  have space (t x : ℝ) (hx : x ∈ Ioo 0 π) : deriv (u t) x = A t * x := by
    have hd : HasDerivAt (fun y : ℝ => A t * (t + y * y / 2)) (A t * x) x := by
      rw [show A t * x = A t * ((1 * x + x * 1) / 2) by ring]
      exact ((((hasDerivAt_id' x).mul (hasDerivAt_id' x)).div_const 2).const_add t).const_mul
        (A t)
    apply HasDerivAt.deriv
    apply hd.congr_of_eventuallyEq
    filter_upwards [isOpen_Ioo.mem_nhds hx] with y hy
    exact if_pos hy
  obtain ⟨M, hM⟩ := H 2 (by norm_num) u
    ⟨0, fun x _ => by simp [u, A]⟩ (by
      intro t ht x hx
      have he : deriv (u t) =ᶠ[𝓝 x] fun y => A t * y := by
        filter_upwards [isOpen_Ioo.mem_nhds hx] with y hy
        exact space t y hy
      exact sub_eq_zero.mpr ((time t x ht.1 hx).trans
        (he.deriv_eq.trans (hasDerivAt_const_mul (A t)).deriv).symm)) (by
      intro t _
      exact ⟨minimum (u t) 0 (by simp [u]) (pos t),
        minimum (u t) π (by simp [u]) (pos t)⟩)
  obtain ⟨n, hn⟩ := exists_nat_gt (max M 1)
  have hn' := (max_lt_iff.mp hn).2
  let t : ℝ := ((n : ℝ) + 1 / 2)⁻¹
  have ht : t ∈ Ioo (0 : ℝ) 2 := by
    refine ⟨by unfold t; positivity, ?_⟩
    unfold t
    rw [inv_lt_iff_one_lt_mul₀ (by positivity)]
    linarith
  have ha : A t = n := by
    apply active t n ht.1 <;> unfold t <;> rw [inv_inv] <;> linarith
  have hx : π / 2 ∈ Ioo (0 : ℝ) π := ⟨by linarith [pi_pos], by linarith [pi_pos]⟩
  have hb := hM t ht _ hx
  rw [time t _ ht.1 hx, ha, abs_of_nonneg (Nat.cast_nonneg _)] at hb
  exact (not_le_of_gt (max_lt_iff.mp hn).1) hb
