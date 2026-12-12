import OMAStatements.S_mo_409354
import Mathlib

/-!
Find a negative real root below minus the quadratic coefficient by continuity.
The other two roots have positive sum, so choose the square-root sign giving
nonnegative real part in the quadratic formula.
-/

open OMA.S_mo_409354 Filter in
theorem OMA.solution : type_of% @OMA.S_mo_409354.main := by
  intro k r s hk _ hs
  have det (z : ℂ) :
      Matrix.det (z • (1 : Matrix (Fin 4) (Fin 4) ℂ) - jacobianAtZero k r s) =
        (z + 1) * (z^3 + (s+1 : ℂ)*z^2 + (s*(1+k-r) : ℂ)*z + (s*k : ℂ)) := by
    let A : Matrix (Fin 4) (Fin 4) ℂ :=
      !![z,-1,0,0; s*k,z+s,-s,0; 0,-r,z+1,0; 0,0,0,z+1]
    have he : z • (1 : Matrix (Fin 4) (Fin 4) ℂ) - jacobianAtZero k r s = A := by
      ext i j
      fin_cases i <;> fin_cases j
      · change z * 1 - (0) = z
        ring
      · change z * 0 - (1) = -1
        ring
      · change z * 0 - (0) = 0
        ring
      · change z * 0 - (0) = 0
        ring
      · change z * 0 - (-(s*k : ℂ)) = (s*k : ℂ)
        ring
      · change z * 1 - (-(s : ℂ)) = z+s
        ring
      · change z * 0 - ((s : ℂ)) = -(s : ℂ)
        ring
      · change z * 0 - (0) = 0
        ring
      · change z * 0 - (0) = 0
        ring
      · change z * 0 - ((r : ℂ)) = -(r : ℂ)
        ring
      · change z * 1 - (-1) = z+1
        ring
      · change z * 0 - (0) = 0
        ring
      · change z * 0 - (0) = 0
        ring
      · change z * 0 - (0) = 0
        ring
      · change z * 0 - (0) = 0
        ring
      · change z * 1 - (-1) = z+1
        ring
    rw [he, Matrix.det_succ_row_zero, Fin.sum_univ_four]
    have h2 : A 0 2 = 0 := rfl
    have h3 : A 0 3 = 0 := rfl
    rw [h2,h3,mul_zero,mul_zero,zero_mul,zero_mul,add_zero,add_zero,
      Matrix.det_fin_three, Matrix.det_fin_three]
    change (-1 : ℂ)^0 * z * ((z+s)*(z+1)*(z+1) - (z+s)*0*0 -
      (-s)*(-r)*(z+1) + (-s)*0*0 + 0*(-r)*0 - 0*(z+1)*0) +
      (-1 : ℂ)^1 * (-1) * ((s*k : ℂ)*(z+1)*(z+1) - (s*k : ℂ)*0*0 -
      (-s)*0*(z+1) + (-s)*0*0 + 0*0*0 - 0*(z+1)*0) = _
    ring
  refine ⟨?_, det, ?_⟩
  · intro x X Y Z
    constructor
    · rintro ⟨rfl,h,hY,hZ⟩
      simp at hY hZ
      subst Y Z
      simpa [hs.ne', hk.ne'] using h
    · rintro ⟨rfl,rfl,rfl,rfl⟩
      simp
  intro hr
  have cubic (a b c : ℝ) (h : a*b < c) :
      ∃ z : ℂ, z^3 + a*z^2 + b*z + c = 0 ∧ 0 < z.re := by
    let f := fun x : ℝ => x * ((x-a)*x + b)
    have ht : Tendsto f atTop atTop := by
      unfold f
      simp only [sub_eq_add_neg]
      exact tendsto_id.atTop_mul_atTop₀ (tendsto_atTop_add_const_right _ b
        ((tendsto_atTop_add_const_right _ (-a) tendsto_id).atTop_mul_atTop₀ tendsto_id))
    have ha : f a < c := by simpa [f] using h
    obtain ⟨x,hx,he⟩ := intermediate_value_Ici (a := a) (f := f)
      (by unfold f; fun_prop) ht ha.le
    have hax : a < x := lt_of_le_of_ne hx (by rintro rfl; exact ha.ne he)
    let d : ℂ := ((x : ℂ)-a)^2 - 4*((x-a : ℂ)*x+b)
    obtain ⟨w,hw⟩ := IsAlgClosed.exists_pow_nat_eq d (by decide : 0 < 2)
    have hw' : ∃ u : ℂ, u^2 = d ∧ 0 ≤ u.re := by
      rcases le_total 0 w.re with h0 | h0
      · exact ⟨w,hw,h0⟩
      · exact ⟨-w,by rw [neg_sq,hw],by simpa using h0⟩
    obtain ⟨u,hu,h0⟩ := hw'
    let z : ℂ := (x-a+u)/2
    have hz : z^2 + (a-x : ℂ)*z + ((x-a : ℂ)*x+b) = 0 := by
      unfold z
      unfold d at hu
      linear_combination hu / 4
    have hc : (x : ℂ) * ((x-a : ℂ)*x+b) = c := by
      unfold f at he
      exact_mod_cast he
    refine ⟨z,?_,?_⟩
    · linear_combination (z + x) * hz - hc
    · simp [z]
      linarith
  have h : (s+1)*(s*(1+k-r)) < s*k := by
    have hl := (lt_div_iff₀ (by linarith : 0 < s+1)).mp (show 1+k-r < k/(s+1) by linarith)
    nlinarith [mul_lt_mul_of_pos_left hl hs]
  obtain ⟨z,hz,hp⟩ := cubic _ _ _ h
  push_cast at hz
  exact ⟨z,by rw [det,hz,mul_zero],hp⟩
