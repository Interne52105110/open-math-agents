import OMAStatements.S_mo_289889
import Mathlib

/-!
If t x is an integer vector m with t > 0, then x = (1/t) m and F = G x = (1/t) G m by
homogeneity; conversely F = s G m = G (s m) gives x = s m by injectivity. For the second
criterion, if b_i x_i = s a_i with b_i > 0, the period (prod b_j)/s makes every coordinate
an integer, namely a_i times the product of the other b_j.
-/

theorem OMA.solution : type_of% @OMA.S_mo_289889.main := by
  intro n G F x hG hhom hGx
  subst hGx
  unfold OMA.S_mo_289889.circle
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · rintro ⟨hx, t, ht, ha⟩
    choose a ha using ha
    refine ⟨a, 1 / t, ?_, by positivity, ?_⟩
    · intro h0
      apply hx
      funext i
      have h := ha i
      rw [h0, Pi.zero_apply, Int.cast_zero] at h
      rcases mul_eq_zero.mp h with h' | h'
      · exact absurd h' ht.ne'
      · exact h'
    · have hxeq : x = fun i => 1 / t * (fun j => (a j : ℝ)) i := by
        funext i
        show x i = 1 / t * (a i : ℝ)
        rw [← ha i, ← mul_assoc, one_div, inv_mul_cancel₀ ht.ne', one_mul]
      rw [hxeq]
      exact hhom _ _
  · rintro ⟨m, s, hm, hs, hF⟩
    have hxeq : x = fun i => s * (fun j => (m j : ℝ)) i := hG (hF.trans (hhom s _).symm)
    refine ⟨?_, 1 / s, by positivity, fun i => ⟨m i, ?_⟩⟩
    · intro h0
      apply hm
      funext i
      have h1 : s * (m i : ℝ) = 0 := by
        have := congrFun hxeq i
        simp only [h0, Pi.zero_apply] at this
        linarith
      rcases mul_eq_zero.mp h1 with h | h
      · exact absurd h hs.ne'
      · show m i = 0
        exact_mod_cast h
    · rw [congrFun hxeq i]
      show 1 / s * (s * (m i : ℝ)) = m i
      rw [← mul_assoc, one_div, inv_mul_cancel₀ hs.ne', one_mul]
  · rintro ⟨hx, t, ht, ha⟩
    refine ⟨hx, 1 / t, by positivity, fun i => ?_⟩
    obtain ⟨a, hai⟩ := ha i
    refine ⟨a, 1, one_pos, ?_⟩
    rw [← hai, Nat.cast_one, one_mul, ← mul_assoc, one_div, inv_mul_cancel₀ ht.ne', one_mul]
  · rintro ⟨hx, s, hs, h⟩
    choose a b hb hab using h
    refine ⟨hx, (∏ j, (b j : ℝ)) / s,
      div_pos (Finset.prod_pos fun j _ => by exact_mod_cast hb j) hs,
      fun i => ⟨a i * ∏ j ∈ Finset.univ.erase i, (b j : ℤ), ?_⟩⟩
    have hP : ∏ j, (b j : ℝ) = (b i : ℝ) * ∏ j ∈ Finset.univ.erase i, (b j : ℝ) :=
      (Finset.mul_prod_erase _ _ (Finset.mem_univ i)).symm
    rw [hP]
    push_cast
    rw [div_mul_eq_mul_div, div_eq_iff hs.ne']
    linear_combination (∏ j ∈ Finset.univ.erase i, (b j : ℝ)) * hab i
