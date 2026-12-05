import OMAStatements.S_mo_142829
import Mathlib

/-!
(1) Direct evaluation of A on u at each vertex. (2) On the pairs, an eigenvector with
|r| > 1 vanishes (r² x = x or r x = 0); on the four-cycle the equations force x constant on each
side with 2q = r p, 2p = r q, so (r² - 4) p = (r² - 4) q = 0, hence r = ±2 and x is a multiple
of u (r/2). (3) The indicator of one pair vertex; the deviation at its partner is ±1/2.
-/

theorem OMA.solution : type_of% @OMA.S_mo_142829.main := by
  intro n hn b
  refine ⟨?_, ?_, ?_⟩
  · intro s hs
    funext v
    rcases v with ⟨s', t⟩ | ⟨i, t⟩
    · cases s'
      · show s + s = 2 * s * 1
        ring
      · show (1 : ℝ) + 1 = 2 * s * s
        rcases hs with rfl | rfl <;> norm_num
    · show (if b = true then (0 : ℝ) else 0) = 2 * s * 0
      simp
  · intro r x hr hx h
    have e : ∀ v, OMA.S_mo_142829.A n b x v = r * x v := fun v => congrFun h v
    have r1 : 1 < r ^ 2 := by
      have := sq_abs r
      nlinarith [abs_nonneg r]
    have r0 : r ≠ 0 := by
      rintro rfl
      norm_num at r1
    have hinr : ∀ i t, x (.inr (i, t)) = 0 := by
      intro i t
      have e1 := e (.inr (i, t))
      have e2 := e (.inr (i, !t))
      change (if b = true then x (.inr (i, !t)) else 0) = r * x (.inr (i, t)) at e1
      change (if b = true then x (.inr (i, !!t)) else 0) = r * x (.inr (i, !t)) at e2
      rw [Bool.not_not] at e2
      cases b
      · rw [if_neg Bool.false_ne_true] at e1
        exact (mul_eq_zero.mp e1.symm).resolve_left r0
      · rw [if_pos rfl] at e1 e2
        have h2 : (r ^ 2 - 1) * x (.inr (i, t)) = 0 := by
          linear_combination (-r) * e1 - e2
        exact (mul_eq_zero.mp h2).resolve_left (sub_ne_zero.mpr (ne_of_gt r1))
    have e1 := e (.inl (false, false))
    have e2 := e (.inl (false, true))
    have e3 := e (.inl (true, false))
    have e4 := e (.inl (true, true))
    change x (.inl (true, false)) + x (.inl (true, true)) = r * x (.inl (false, false)) at e1
    change x (.inl (true, false)) + x (.inl (true, true)) = r * x (.inl (false, true)) at e2
    change x (.inl (false, false)) + x (.inl (false, true)) = r * x (.inl (true, false)) at e3
    change x (.inl (false, false)) + x (.inl (false, true)) = r * x (.inl (true, true)) at e4
    have hpp : x (.inl (false, true)) = x (.inl (false, false)) :=
      mul_left_cancel₀ r0 (e2.symm.trans e1)
    have hqq : x (.inl (true, true)) = x (.inl (true, false)) :=
      mul_left_cancel₀ r0 (e4.symm.trans e3)
    have hP : (r ^ 2 - 4) * x (.inl (false, false)) = 0 := by
      linear_combination (-r) * e1 - 2 * e3 + 2 * hpp + r * hqq
    have hQ : (r ^ 2 - 4) * x (.inl (true, false)) = 0 := by
      linear_combination (-r) * e3 - 2 * e1 + 2 * hqq + r * hpp
    by_cases r4 : r ^ 2 = 4
    · refine ⟨r / 2, ?_, by ring, x (.inl (false, false)), ?_⟩
      · have h5 : (r - 2) * (r + 2) = 0 := by linear_combination r4
        rcases mul_eq_zero.mp h5 with h6 | h6
        · left
          linarith
        · right
          linarith
      · funext v
        rcases v with ⟨s, t⟩ | ⟨i, t⟩
        · cases s <;> cases t
          · show x (.inl (false, false)) = x (.inl (false, false)) * 1
            ring
          · show x (.inl (false, true)) = x (.inl (false, false)) * 1
            linear_combination hpp
          · show x (.inl (true, false)) = x (.inl (false, false)) * (r / 2)
            linear_combination (1 / 2) * e1 - (1 / 2) * hqq
          · show x (.inl (true, true)) = x (.inl (false, false)) * (r / 2)
            linear_combination (1 / 2) * e1 + (1 / 2) * hqq
        · show x (.inr (i, t)) = x (.inl (false, false)) * 0
          rw [mul_zero]
          exact hinr i t
    · have hp0 := (mul_eq_zero.mp hP).resolve_left (sub_ne_zero.mpr r4)
      have hq0 := (mul_eq_zero.mp hQ).resolve_left (sub_ne_zero.mpr r4)
      exfalso
      apply hx
      funext v
      rcases v with ⟨s, t⟩ | ⟨i, t⟩
      · cases s <;> cases t
        · exact hp0
        · exact hpp.trans hp0
        · exact hq0
        · exact hqq.trans hq0
      · exact hinr i t
  · refine ⟨fun v => if v = Sum.inr (⟨0, hn⟩, false) then 1 else 0, ?_, ?_⟩
    · rw [Finset.sum_eq_single (Sum.inr (⟨0, hn⟩, false))]
      · simp
      · intro v _ hv
        simp [hv]
      · intro h
        exact absurd (Finset.mem_univ _) h
    · refine le_trans ?_ (Finset.single_le_sum (fun v _ => sq_nonneg _)
        (Finset.mem_univ (Sum.inr (⟨0, hn⟩, true))))
      cases b <;> norm_num [OMA.S_mo_142829.A]
