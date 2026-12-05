import OMAStatements.S_mo_489520
import Mathlib

/-!
Part 1: induction on n with the chain rule, the derivative of the composite being the product of
the local derivatives. Part 2: F i z is (plus or minus 2) z inside the open unit disc and 0 outside.
Both maps have derivative of modulus 2 at 0, but every orbit has norm 2^n |z| until it leaves the disc,
after which it is 0 forever.
-/

open OMA.S_mo_489520 in
theorem OMA.solution : type_of% @OMA.S_mo_489520.main := by
  refine ⟨fun F s z d h n => ?_, ?_⟩
  · induction n with
    | zero =>
      rw [Finset.prod_range_zero]
      exact hasDerivAt_id' z
    | succ n ih =>
      have := (h n).comp z ih
      rw [Finset.prod_range_succ, mul_comm]
      exact this
  · have hc : ∀ b : Bool, ‖(if b then (2 : ℂ) else -2)‖ = 2 := by
      intro b
      cases b <;> norm_num
    have key : ∀ (F : Bool → ℂ → ℂ),
        (∀ i w, F i w = if ‖w‖ < 1 then (if i then (2 : ℂ) else -2) * w else 0) →
        ∀ z s, ∃ N, ∀ n ≥ N, orbit F s z n = 0 := by
      intro F hF z s
      have hstep : ∀ n, orbit F s z (n + 1) = F (s n) (orbit F s z n) := fun n => rfl
      have hZ : ∀ n, orbit F s z n = 0 → ∀ m ≥ n, orbit F s z m = 0 := by
        intro n hn m hm
        induction m, hm using Nat.le_induction with
        | base => exact hn
        | succ m _ ih => rw [hstep, ih, hF]; simp
      have hD : ∀ n, orbit F s z n = 0 ∨ ‖orbit F s z n‖ = 2 ^ n * ‖z‖ := by
        intro n
        induction n with
        | zero =>
          right
          rw [pow_zero, one_mul]
          rfl
        | succ n ih =>
          rw [hstep, hF]
          rcases ih with h | h
          · left
            rw [h]
            simp
          · by_cases hlt : ‖orbit F s z n‖ < 1
            · right
              rw [if_pos hlt, norm_mul, h, hc, pow_succ]
              ring
            · left
              rw [if_neg hlt]
      by_cases hz : z = 0
      · exact ⟨0, hZ 0 hz⟩
      · have hpos : 0 < ‖z‖ := norm_pos_iff.mpr hz
        obtain ⟨N, hN⟩ := pow_unbounded_of_one_lt (1 / ‖z‖) (one_lt_two : (1 : ℝ) < 2)
        have hbig : 1 < 2 ^ N * ‖z‖ := by rwa [div_lt_iff₀ hpos] at hN
        have h1 : orbit F s z (N + 1) = 0 := by
          rw [hstep, hF]
          rcases hD N with h | h
          · rw [h]
            simp
          · have hge : ¬ ‖orbit F s z N‖ < 1 := not_lt.mpr (by rw [h]; exact hbig.le)
            rw [if_neg hge]
        exact ⟨N + 1, hZ (N + 1) h1⟩
    refine ⟨fun i w => if ‖w‖ < 1 then (if i then (2 : ℂ) else -2) * w else 0,
      fun i => if i then (2 : ℂ) else -2, ?_, ?_, key _ (fun _ _ => rfl)⟩
    · intro hF
      have h1 := congrFun hF (1 / 2)
      norm_num at h1
    · intro i
      refine ⟨Measurable.ite (measurableSet_lt measurable_norm measurable_const)
        (measurable_const.mul measurable_id) measurable_const, by simp, ?_, hc i⟩
      have hlin := (hasDerivAt_id' (0 : ℂ)).const_mul (if i then (2 : ℂ) else -2)
      rw [mul_one] at hlin
      refine hlin.congr_of_eventuallyEq
        (Filter.eventually_of_mem (Metric.ball_mem_nhds 0 one_pos) fun w hw => ?_)
      rw [mem_ball_zero_iff] at hw
      show (if ‖w‖ < 1 then (if i then (2 : ℂ) else -2) * w else 0) = _
      rw [if_pos hw]
