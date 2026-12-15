import OMAStatements.S_mo_265272
import Mathlib

/-!
Differentiate the kinetic and potential terms explicitly. The multiplier equation kills both
squared residuals, and the stress formula follows from the planar sum of squares identity.
-/

open OMA.S_mo_265272 in
theorem OMA.solution : type_of% @OMA.S_mo_265272.main := by
  intro d u p q z lap
  have hm : 0 < m u := by unfold m; positivity
  have dm : HasDerivAt m (m u) u := (Real.hasDerivAt_exp u).const_mul 4
  let R (r : ℝ) := d.ax + d.by' - m r*d.Hx
  let S (r : ℝ) := d.bx - d.ay - m r*d.Hy
  have dr : HasDerivAt R (-(m u*d.Hx)) u := (dm.mul_const d.Hx).const_sub _
  have ds : HasDerivAt S (-(m u*d.Hy)) u := (dm.mul_const d.Hy).const_sub _
  have du (e v : ℝ) : deriv (fun r => L d e r p q v) u =
      -(2*m u*d.H^2 - e*2*(d.a^2+d.b^2)/m u) +
        v*(2*R u*(-(m u*d.Hx))+2*S u*(-(m u*d.Hy))) := by
    have h := ((((dm.const_mul 2).mul_const (d.H^2)).add
      ((hasDerivAt_const u (e*2*(d.a^2+d.b^2))).div dm hm.ne')).const_sub
      ((p^2+q^2)/2)).add (((dr.pow 2).add (ds.pow 2)).const_mul v)
    refine h.deriv.trans ?_
    norm_num
    field_simp
    ring
  have dz : deriv (L d 1 u p q) z = R u^2 + S u^2 := by
    have h := ((hasDerivAt_id' z).mul_const (R u^2 + S u^2)).const_add
      ((p^2+q^2)/2 - (2*m u*d.H^2 + 1*2*(d.a^2+d.b^2)/m u))
    exact h.deriv.trans (one_mul _)
  have dp (e : ℝ) : px d e u p q z = p ∧ py d e u p q z = q := by
    let A := 2*m u*d.H^2 + e*2*(d.a^2+d.b^2)/m u
    let B := z*(R u^2+S u^2)
    constructor
    · have h := (((((hasDerivAt_id' p).pow 2).add_const (q^2)).div_const 2).sub_const A).add_const B
      exact h.deriv.trans (by norm_num)
    · have h := (((((hasDerivAt_id' q).pow 2).const_add (p^2)).div_const 2).sub_const A).add_const B
      exact h.deriv.trans (by norm_num)
  refine ⟨dp,?_,?_,?_⟩
  · have eq : codazzi d u ↔ R u = 0 ∧ S u = 0 := by
      simp only [codazzi,R,S,sub_eq_zero]
    rw [dz,du,eq]
    have key : -lap / (2*m u) = detS d u ↔
        -(2*m u*d.H^2 - 1*2*(d.a^2+d.b^2)/m u) = lap := by
      unfold detS
      field_simp
      constructor <;> intro h <;> linarith
    rw [key]
    constructor
    · rintro ⟨h,hz⟩
      have hr : R u = 0 := by nlinarith [sq_nonneg (S u)]
      have hs : S u = 0 := by nlinarith [sq_nonneg (R u)]
      exact ⟨by simpa [hr,hs] using h,hr,hs⟩
    · rintro ⟨h,hr,hs⟩
      rw [h]
      simp [hr,hs]
  · intro h
    have hz : z*(R u^2+S u^2) = 0 := by
      rcases h with ⟨h₁,h₂⟩|h
      · simp [R,S,h₁,h₂]
      · rw [h,zero_mul]
    have aux (e W : ℝ) (hw : L d e u p q z = m u*(2*spinSq u p q - W)) :
        meaning d e u p q z W := by
      refine ⟨hw,?_⟩
      intro X Y
      rw [stress,(dp e).1,(dp e).2,hw,spinSq]
      field_simp
      ring
    constructor <;> apply aux <;> unfold L <;> rw [show z*((d.ax + d.by' - m u*d.Hx)^2 +
      (d.bx - d.ay - m u*d.Hy)^2) = 0 from hz]
    · unfold shapeSq spinSq
      field_simp
      ring
    · unfold detS spinSq
      field_simp
      ring
  · intro A hH ha e
    rw [du,hH,ha,Real.exp_neg,m]
    field_simp
    constructor <;> intro h <;> linarith
