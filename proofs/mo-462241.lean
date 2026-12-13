import OMAStatements.S_mo_462241
import Mathlib

/-!
Differentiate the squared norm along a line and apply the square root
and quotient rules. Dropping the squared projection bounds the Hessian.
-/

open OMA.S_mo_462241 in
theorem OMA.solution : type_of% @OMA.S_mo_462241.main := by
  intro d e he z
  have hn : 0 ≤ eucNormSq z := Finset.sum_nonneg (s := Finset.univ) fun i _ => mul_self_nonneg (z i)
  have hp : 0 < eucNormSq z + e ^ 2 := by positivity
  have hr : 0 < regNorm e z := Real.sqrt_pos.2 hp
  have hl : Real.sqrt (eucNormSq z) ≤ regNorm e z :=
    Real.sqrt_le_sqrt (le_add_of_nonneg_right (sq_nonneg _))
  have hg (x v : Fin d → ℝ) :
      eucInner (gradRegNorm e x) v = eucInner x v / regNorm e x := by
    simp only [eucInner, gradRegNorm, div_mul_eq_mul_div, Finset.sum_div]
  have hb (v : Fin d → ℝ) : hessRegNorm e z v ≤ eucNormSq v / regNorm e z := by
    unfold hessRegNorm
    rw [div_le_div_iff₀ (by positivity) hr]
    nlinarith [mul_nonneg (sq_nonneg (eucInner z v)) hr.le]
  refine ⟨hl, ?_, ?_, ?_⟩
  · apply (Real.sqrt_le_iff).2
    exact ⟨by positivity, by nlinarith [Real.sq_sqrt hn, mul_nonneg (Real.sqrt_nonneg (eucNormSq z)) he.le]⟩
  · intro v
    let x := fun (t : ℝ) (i : Fin d) => z i + t * v i
    have hx : x 0 = z := by ext i; simp [x]
    have dx (i : Fin d) : HasDerivAt (fun t => x t i) (v i) 0 := by
      simpa [x] using (((hasDerivAt_id' (0 : ℝ)).mul_const (v i)).const_add (z i))
    have ds : HasDerivAt (fun t => eucNormSq (x t)) (2 * eucInner z v) 0 := by
      unfold eucNormSq eucInner
      rw [Finset.mul_sum]
      apply HasDerivAt.fun_sum
      intro i _
      convert! (dx i).mul (dx i) using 1
      rw [hx]
      ring
    have dr : HasDerivAt (fun t => regNorm e (x t)) (eucInner z v / regNorm e z) 0 := by
      have hh := (ds.add_const (e ^ 2)).sqrt (by rw [hx]; exact hp.ne')
      rw [hx] at hh
      unfold regNorm
      convert! hh using 1
      ring
    refine ⟨by rw [hg]; exact dr, ?_, hb v⟩
    have dn : HasDerivAt (fun t => eucInner (x t) v) (eucNormSq v) 0 := by
      unfold eucNormSq eucInner
      apply HasDerivAt.fun_sum
      intro i _
      exact (dx i).mul_const (v i)
    simp_rw [hg]
    change HasDerivAt (fun t => eucInner (x t) v / regNorm e (x t)) _ _
    convert! dn.fun_div dr (by rw [hx]; exact hr.ne') using 1
    rw [hx]
    unfold hessRegNorm
    field_simp
  · intro b s ρ hρ h
    have hsum := Finset.sum_le_sum (s := Finset.univ) (fun j _ => hb (s j))
    rw [← Finset.sum_div] at hsum
    rw [hg]
    apply le_trans (add_le_add_right (mul_le_mul_of_nonneg_left hsum (by norm_num : (0:ℝ) ≤ 1/2)) _)
    rw [← mul_div_assoc (1/2 : ℝ) (∑ j, eucNormSq (s j)), ← add_div, div_le_iff₀ hr]
    nlinarith [mul_le_mul_of_nonneg_right hl hρ]
