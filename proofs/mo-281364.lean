import OMAStatements.S_mo_281364
import Mathlib

/-!
Induction on t. One step of the matrix power averages over the next pair of cells; the sum over
live pairs equals the sum over all pairs because survive vanishes on the diagonal, and summing
the transition weights P against a function is the average over the four moves.
-/

open OMA.S_mo_281364 in
theorem OMA.solution : type_of% @OMA.S_mo_281364.main := by
  intro n t
  have hP : ∀ (a : Cell n) (G : Cell n → ℚ),
      ∑ a', P a a' * G a' = ∑ d : Bool × Bool, G (move a d) / 4 := by
    intro a G
    simp only [P, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun d _ => ?_
    simp only [ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true]
    ring
  have hzero : ∀ t (a : Cell n), survive t a a = 0 := by
    intro t a
    cases t <;> simp [survive]
  have hsum : ∀ F : Cell n → Cell n → ℚ, (∀ a, F a a = 0) →
      ∑ s' : Live n, F s'.val.1 s'.val.2 = ∑ a', ∑ b', F a' b' := by
    intro F hF
    rw [← Finset.sum_subtype (p := fun p : Cell n × Cell n => p.1 ≠ p.2)
      (Finset.univ.filter fun p : Cell n × Cell n => p.1 ≠ p.2) (by simp) (fun p => F p.1 p.2)]
    rw [Finset.sum_filter_of_ne, Fintype.sum_prod_type]
    intro p _ hp h
    exact hp (by rw [← h]; exact hF _)
  induction t with
  | zero =>
    intro s
    simp [survive, s.property]
  | succ t ih =>
    intro s
    have h1 : ((Q n * Q n ^ t).mulVec fun _ => 1) s
        = ∑ s', Q n s s' * ((Q n ^ t).mulVec fun _ => 1) s' := by
      rw [← Matrix.mulVec_mulVec]
      rfl
    rw [pow_succ', h1, survive.eq_2, if_neg s.2]
    simp only [← ih, Q]
    rw [hsum (fun a' b' => P s.val.1 a' * P s.val.2 b' * survive t a' b')
      (fun a => by simp only [hzero, mul_zero])]
    simp only [mul_assoc, ← Finset.mul_sum]
    simp only [hP, Finset.sum_div, div_div]
    norm_num
