import OMAStatements.S_mo_362117
import Mathlib

/-!
Compare the relation at opposite square roots. The even part gives B,
and multiplying the odd part by the root gives the polynomial A r X.
-/

open OMA.S_mo_362117 Polynomial in
theorem OMA.solution : type_of% @OMA.S_mo_362117.main := by
  have hb (z : ℂ) : branch z ↔ z = 0 := by
    unfold branch cover
    norm_num [deriv_pow_field, eq_comm]
  refine ⟨fun _ _ => sq_eq_sq_iff_eq_or_eq_neg, hb, ?_, ?_⟩
  · intro r hr
    refine ⟨fun w hw => mul_div_cancel_left₀ w hw, ?_, ?_, ?_⟩
    · intro w
      unfold gen constantTerm cover
      ring
    · intro A B h
      have aux (z : ℂ) : (A * r * X).eval z = 0 ∧ B.eval z = 0 := by
        obtain ⟨w, rfl⟩ := IsAlgClosed.exists_pow_nat_eq z (show 0 < 2 by decide)
        have hp := h w
        have hn := h (-w)
        simp only [gen, cover, neg_sq] at hp hn
        rw [eval_mul, eval_mul, eval_X]
        constructor
        · linear_combination w / 2 * hp - w / 2 * hn
        · linear_combination hp / 2 + hn / 2
      have hz : A * r * X = 0 := Polynomial.funext fun z => by
        rw [eval_zero]
        exact (aux z).1
      exact ⟨(mul_eq_zero.mp ((mul_eq_zero.mp hz).resolve_right X_ne_zero)).resolve_right hr,
        Polynomial.funext fun z => by rw [eval_zero]; exact (aux z).2⟩
    · intro z
      simp [disc, constantTerm, hb]
  · refine ⟨?_, ?_, by simp [hb]⟩
    · intro h
      have e := congrArg (Polynomial.eval (0 : ℂ)) h
      simp at e
    · simp [disc, constantTerm]
