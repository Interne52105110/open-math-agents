import OMAStatements.S_mo_439662
import Mathlib

/-!
`drift 0 = 0` and `drift` is odd on `[0, ∞)`. For `peanoPos c` the derivative is computed
piecewise: constant `0` left of `c`, equal to `(y - c) * (y - c)` right of `c`, and at `c`
the one-sided derivatives (on `Iic c` and `Ici c`) are both `0`. The negative solution
follows by negation. Distinctness: evaluate at `max c₁ c₂` resp. at `c₁ + c₂ + 1`.
-/

open OMA.S_mo_439662 in
theorem OMA.solution : type_of% @OMA.S_mo_439662.main := by
  have hd0 : drift 0 = 0 := by
    rw [drift, if_neg (lt_irrefl 0), if_neg (lt_irrefl 0)]
  have hodd : ∀ x : ℝ, 0 ≤ x → drift (-x) = -drift x := by
    intro x hx
    rcases hx.eq_or_lt with h | h
    · rw [← h, neg_zero, hd0, neg_zero]
    · rw [drift, drift, if_neg (not_lt.mpr (by linarith : -x ≤ 0)),
        if_pos (by linarith : -x < 0), if_pos h, neg_neg]
  have hnn : ∀ c t : ℝ, 0 ≤ peanoPos c t := by
    intro c t
    show 0 ≤ (if t ≤ c then (0 : ℝ) else (t - c) ^ 2)
    split_ifs
    · exact le_rfl
    · exact sq_nonneg _
  have hP : ∀ c t : ℝ, HasDerivAt (peanoPos c) (drift (peanoPos c t)) t := by
    intro c t
    have hmul : ∀ s : ℝ, HasDerivAt (fun y : ℝ => (y - c) * (y - c)) (1 * (s - c) + (s - c) * 1) s :=
      fun s => ((hasDerivAt_id' s).sub_const c).mul ((hasDerivAt_id' s).sub_const c)
    rcases lt_trichotomy t c with h | h | h
    · have hval : peanoPos c t = 0 := if_pos h.le
      rw [hval, hd0]
      exact (hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq
        (Filter.eventually_of_mem (Iio_mem_nhds h) fun y hy => if_pos (Set.mem_Iio.mp hy).le)
    · have hval : peanoPos c c = 0 := if_pos le_rfl
      rw [h, hval, hd0]
      have hL : HasDerivWithinAt (peanoPos c) 0 (Set.Iic c) c :=
        (hasDerivAt_const c (0 : ℝ)).hasDerivWithinAt.congr (fun y hy => if_pos hy) hval
      have hR : HasDerivWithinAt (peanoPos c) 0 (Set.Ici c) c :=
        ((hmul c).congr_deriv (by ring)).hasDerivWithinAt.congr (fun y hy => by
          show (if y ≤ c then (0 : ℝ) else (y - c) ^ 2) = (y - c) * (y - c)
          rcases (Set.mem_Ici.mp hy).eq_or_lt with h' | h'
          · rw [if_pos h'.ge, ← h', sub_self, mul_zero]
          · rw [if_neg (not_le.mpr h'), sq])
          (show peanoPos c c = (c - c) * (c - c) by rw [hval, sub_self, mul_zero])
      exact (hL.union hR).hasDerivAt (by rw [Set.Iic_union_Ici]; exact Filter.univ_mem)
    · have hval : peanoPos c t = (t - c) ^ 2 := if_neg (not_le.mpr h)
      have hdr : drift ((t - c) ^ 2) = 2 * (t - c) := by
        rw [drift, if_pos (pow_pos (sub_pos.mpr h) 2), Real.sqrt_sq (sub_pos.mpr h).le]
      rw [hval, hdr]
      exact ((hmul t).congr_deriv (by ring)).congr_of_eventuallyEq
        (Filter.eventually_of_mem (Ioi_mem_nhds h) fun y hy => by
          show (if y ≤ c then (0 : ℝ) else (y - c) ^ 2) = (y - c) * (y - c)
          rw [if_neg (not_le.mpr (Set.mem_Ioi.mp hy)), sq])
  refine ⟨fun t => ?_, fun c hc => ⟨if_pos hc, ?_, hP c, fun t => ?_⟩, ?_, ?_⟩
  · rw [hd0]
    exact hasDerivAt_const t 0
  · show -(if (0 : ℝ) ≤ c then (0 : ℝ) else (0 - c) ^ 2) = 0
    rw [if_pos hc, neg_zero]
  · exact ((hP c t).neg).congr_deriv (hodd _ (hnn c t)).symm
  · intro c1 c2 _ _ hne h
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · have h1 := congrFun h c2
      rw [show peanoPos c1 c2 = (c2 - c1) ^ 2 from if_neg (not_le.mpr hlt),
        show peanoPos c2 c2 = 0 from if_pos le_rfl] at h1
      have := pow_pos (sub_pos.mpr hlt) 2
      linarith
    · have h1 := congrFun h c1
      rw [show peanoPos c2 c1 = (c1 - c2) ^ 2 from if_neg (not_le.mpr hlt),
        show peanoPos c1 c1 = 0 from if_pos le_rfl] at h1
      have := pow_pos (sub_pos.mpr hlt) 2
      linarith
  · intro c1 c2 h1 h2 h
    have h3 := congrFun h (c1 + c2 + 1)
    rw [show peanoNeg c2 (c1 + c2 + 1) = -(c1 + c2 + 1 - c2) ^ 2 from
        congrArg Neg.neg (if_neg (not_le.mpr (by linarith))),
      show peanoPos c1 (c1 + c2 + 1) = (c1 + c2 + 1 - c1) ^ 2 from
        if_neg (not_le.mpr (by linarith))] at h3
    have := sq_nonneg (c1 + c2 + 1 - c2)
    have := pow_pos (show (0 : ℝ) < c1 + c2 + 1 - c1 by linarith) 2
    linarith
