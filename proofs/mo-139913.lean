import OMAStatements.S_mo_139913
import Mathlib

/-!
P1 is by unfolding and `Real.sq_sqrt`. P2 is built from the derivatives of `sin` and `cos`.
P3: the tangency condition makes `(x-a, y-b)` a multiple `l` of `(sin t, cos t)`, and incidence
becomes `l * (l - s) = 0`. P5 uses the unit normal `((x-h)/r, (y-k)/r)`. P6 is Cramer's rule for
the two linear equations satisfied by the center `(H, K)`.
-/

open Real OMA.S_mo_139913 in
theorem OMA.solution : type_of% @OMA.S_mo_139913.main := by
  intro R a b t x y u v hR h k r s
  have hh : h = R * sin t := rfl
  have hk : k = R * cos t := rfl
  have hr : r = sqrt ((R*sin t-a)^2+(R*cos t-b)^2) := rfl
  have hs : s = 2*(R-a*sin t-b*cos t) := rfl
  have hr2 : (a-h)^2+(b-k)^2 = r^2 := by
    rw [hr, Real.sq_sqrt (by positivity), hh, hk]; ring
  have hr0 : 0 ≤ r := by rw [hr]; exact Real.sqrt_nonneg _
  have P1 : f R a b t = (h,k,r) ∧ 0 ≤ r ∧ (a-h)^2+(b-k)^2=r^2 := ⟨rfl, hr0, hr2⟩
  have P2 : HasDerivAt (fun z => F a b (R*sin z) (R*cos z) x y)
      (2*R*((y-b)*sin t-(x-a)*cos t)) t := by
    have A1 := ((Real.hasDerivAt_sin t).const_mul R).const_sub x
    have B1 := ((Real.hasDerivAt_cos t).const_mul R).const_sub y
    have C1 := ((Real.hasDerivAt_sin t).const_mul R).const_sub a
    have D1 := ((Real.hasDerivAt_cos t).const_mul R).const_sub b
    have hd := ((A1.mul A1).add (B1.mul B1)).sub ((C1.mul C1).add (D1.mul D1))
    have hfun : (fun z => F a b (R*sin z) (R*cos z) x y) = (fun z =>
        (x - R*sin z)*(x - R*sin z) + (y - R*cos z)*(y - R*cos z)
        - ((a - R*sin z)*(a - R*sin z) + (b - R*cos z)*(b - R*cos z))) := by
      funext z; simp only [F]; ring
    rw [hfun]
    exact hd.congr_deriv (by ring)
  have hsc := Real.sin_sq_add_cos_sq t
  clear_value h k r s
  subst hh hk hs
  refine ⟨P1, P2, ?_, ?_, ?_, ?_⟩
  · constructor
    · rintro ⟨hF, h2⟩
      simp only [F] at hF
      have h2' : (y-b)*sin t - (x-a)*cos t = 0 := by
        rcases mul_eq_zero.mp h2 with h0 | h0
        · linarith
        · exact h0
      obtain ⟨l, hl⟩ : ∃ l : ℝ, l = (x-a)*sin t+(y-b)*cos t := ⟨_, rfl⟩
      have hx : x - a = l * sin t := by
        linear_combination (-sin t)*hl + (-(x-a))*hsc + (-cos t)*h2'
      have hy : y - b = l * cos t := by
        linear_combination (-cos t)*hl + (-(y-b))*hsc + sin t*h2'
      have hprod : l * (l - 2*(R-a*sin t-b*cos t)) = 0 := by
        linear_combination hF - (l^2-2*l*R)*hsc - (x-a+l*sin t+2*(a-R*sin t))*hx
          - (y-b+l*cos t+2*(b-R*cos t))*hy
      rcases mul_eq_zero.mp hprod with h0 | h1
      · left
        exact ⟨by linear_combination hx + sin t * h0, by linear_combination hy + cos t * h0⟩
      · right
        exact ⟨by linear_combination hx + sin t * h1, by linear_combination hy + cos t * h1⟩
    · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
      · exact ⟨by simp only [F]; ring, by ring⟩
      · refine ⟨?_, by ring⟩
        simp only [F]
        linear_combination ((2*(R-a*sin t-b*cos t))^2 - 2*(2*(R-a*sin t-b*cos t))*R) * hsc
  · intro ha hb
    subst ha hb
    ring
  · intro hF hrp
    simp only [F] at hF
    have hne : r ≠ 0 := hrp.ne'
    have m := mul_inv_cancel₀ hne
    have hsum : (x - R*sin t)^2 + (y - R*cos t)^2 = r^2 := by
      linear_combination hF + hr2
    constructor
    · intro hT
      refine ⟨(x-R*sin t)/r, (y-R*cos t)/r, ?_, ?_, ?_, ?_⟩
      · linear_combination (r⁻¹)^2 * hsum + (r*r⁻¹ + 1) * m
      · linear_combination (-(x-R*sin t)) * m
      · linear_combination (-(y-R*cos t)) * m
      · linear_combination r⁻¹ * hT
    · rintro ⟨i, j, -, hx, hy, hij⟩
      linear_combination u*hx + v*hy + r*hij
  · intro D A B hD
    have eD : D = (x-a)*v-(y-b)*u := rfl
    have eA : A = (x^2+y^2-a^2-b^2)/2 := rfl
    have eB : B = x*u+y*v := rfl
    clear_value D A B
    have m := mul_inv_cancel₀ hD
    constructor
    · rintro ⟨H, K, hHK, hF, hT⟩
      simp only [F] at hF
      have e1 : (x-a)*H + (y-b)*K = A := by linear_combination (-1/2)*hF - eA
      have e2 : u*H + v*K = B := by linear_combination -hT - eB
      have c1 : D*H = A*v - (y-b)*B := by linear_combination v*e1 - (y-b)*e2 + H*eD
      have c2 : D*K = (x-a)*B - A*u := by linear_combination (x-a)*e2 - u*e1 + K*eD
      linear_combination D^2*hHK - (A*v-(y-b)*B + D*H)*c1 - ((x-a)*B-A*u + D*K)*c2
    · intro hE
      refine ⟨(A*v-(y-b)*B)/D, ((x-a)*B-A*u)/D, ?_, ?_, ?_⟩
      · linear_combination (D⁻¹)^2 * hE + R^2*(D*D⁻¹+1)*m
      · simp only [F]
        linear_combination -2*eA - 2*A*m + 2*A*D⁻¹*eD
      · linear_combination -eB - B*m + B*D⁻¹*eD
