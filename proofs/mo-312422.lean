import OMAStatements.S_mo_312422
import Mathlib

/-!
Compare section products by centrality. Evaluate a single surviving variable at one.
-/

open OMA.S_mo_312422 in
theorem OMA.solution : type_of% @OMA.S_mo_312422.main := by
  classical
  have w1 : wuSq 1 2 = swClass 3 := by
    norm_num [wuSq, Finset.sum_range_succ, Nat.choose, swClass]
  have w2 : wuSq 2 3 = swClass 2 * swClass 3 + swClass 5 := by
    norm_num [wuSq, Finset.sum_range_succ, Nat.choose, swClass]
  have w4 : wuSq 4 5 = swClass 4 * swClass 5 + swClass 3 * swClass 6 +
      swClass 2 * swClass 7 + swClass 9 := by
    norm_num [wuSq, Finset.sum_range_succ, Nat.choose, swClass]
  have survive (j : ℕ) (hj : 2 ≤ j) (hn : ∀ m : ℕ, j ≠ 2 ^ m + 1) :
      Ideal.Quotient.mk quillenSpinIdeal (swClass j) ≠ 0 := by
    let f := MvPolynomial.eval (fun i : ℕ => if i = j then (1 : ZMod 2) else 0)
    have ev (i : ℕ) (hi : 2 ≤ i) : f (swClass i) = if i = j then 1 else 0 := by
      obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hi
      rw [Nat.add_comm 2]
      simp [f, swClass]
    have sub : quillenSpinIdeal ≤ RingHom.ker f := by
      apply Ideal.span_le.mpr
      rintro _ ⟨m, rfl⟩
      change f (swClass (2 ^ m + 1)) = 0
      rw [ev _ (by exact Nat.succ_le_succ (by positivity : 0 < (2:ℕ) ^ m)),
        if_neg (Ne.symm (hn m))]
    intro h
    have e := RingHom.mem_ker.mp (sub (Ideal.Quotient.eq_zero_iff_mem.mp h))
    rw [ev j hj, if_pos rfl] at e
    exact one_ne_zero e
  refine ⟨?_, ⟨?_, ?_, ?_⟩, ⟨⟨w1,w2,w4⟩, ?_⟩, survive, ?_, ?_, ?_, ?_⟩
  · intro A E G _ _ _ i p s inj cen ker sec
    have de (x : E) : ∃ a, x = i a * s (p x) := by
      obtain ⟨a, ha⟩ := (ker (x * (s (p x))⁻¹)).mp (by simp [sec])
      exact ⟨a, by rw [ha, inv_mul_cancel_right]⟩
    choose b hb using de
    let w := fun g h => b (s g * s h)
    have hw (g h : G) : s g * s h = i (w g h) * s (g * h) := by
      simpa only [map_mul, sec, w] using hb (s g * s h)
    refine ⟨w,b,hw,?_,hb,?_⟩
    · intro x y z
      apply inj
      apply mul_right_cancel (b := s (x * (y * z)))
      rw [map_mul, map_mul, mul_assoc, ← hw, cen _ (s x * _), mul_assoc (s x), ← cen _ (s (y * z)), ← hw y z,
        ← mul_assoc, hw x y, mul_assoc, hw (x * y) z, mul_assoc x, ← mul_assoc (i (w x y)), cen (w x y)]
    · intro x y
      have e : b (x*y) = b x * b y * w (p x) (p y) := by
        apply inj
        apply mul_right_cancel (b := s (p (x*y)))
        rw [← hb, map_mul i, map_mul i, map_mul p, mul_assoc, ← hw,
          mul_assoc, ← mul_assoc (i (b y)), cen (b y) (s (p x)), mul_assoc (s (p x)), ← hb y,
          ← mul_assoc, ← hb x]
      unfold twoCoboundary
      rw [e]
      calc
        _ = w (p x) (p y) * (b x * (b x)⁻¹) * (b y * (b y)⁻¹) := by simp
        _ = _ := by ac_rfl
  · decide
  · rintro ⟨b,h⟩
    have e := h 1 1
    have z := h 0 0
    revert e z
    rw [show (1:ZMod 2)+1 = 0 by decide, zero_add]
    generalize b 0 = a
    generalize b 1 = c
    revert a c
    decide
  · exact ⟨fun x => if x.val < 2 then 0 else 1, by decide⟩
  · intro S _ f h cl
    have a := cl 1 2 h
    rw [w1] at a
    have b := cl 2 3 a
    simp [w2, h] at b
    have c := cl 4 5 b
    simp [w4,h,a,b] at c
    exact ⟨h,a,b,c⟩
  all_goals
    apply survive _ (by decide)
    intro m
    by_cases hm : m < 3
    · interval_cases m <;> decide
    · have := Nat.pow_le_pow_right (by decide : 0 < 2) (show 3 ≤ m by omega)
      omega
