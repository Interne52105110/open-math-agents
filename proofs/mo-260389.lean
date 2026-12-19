import OMAStatements.S_mo_260389
import Mathlib

/-!
Project by subtracting the conjugate of the second coordinate. Linear interpolation contracts the complementary direction. Complex phase rotation supplies the last homotopy.
-/

open OMA.S_mo_260389 ComplexConjugate in
theorem OMA.solution : type_of% @OMA.S_mo_260389.main := by
  refine ⟨?_,?_,?_,by norm_num [disc,dc],?_⟩
  · rintro ⟨x,y,z⟩
    constructor
    · rintro ⟨⟨a,b⟩,h⟩
      rw [← h]
      simp [cover,mul_pow]
    · change x*y = z^2 → _
      intro h
      obtain ⟨a,ha⟩ := IsAlgClosed.exists_pow_nat_eq x (by decide : 0 < 2)
      obtain ⟨b,hb⟩ := IsAlgClosed.exists_pow_nat_eq y (by decide : 0 < 2)
      have e : (a*b)^2 = z^2 := by rw [mul_pow,ha,hb,h]
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp e with e|e
      · exact ⟨(a,b),by simp [cover,ha,hb,e]⟩
      · exact ⟨(-a,b),by simp [cover,ha,hb,e]⟩
  · rintro ⟨a,b⟩ ⟨c,d⟩
    change (a^2,b^2,a*b) = (c^2,d^2,c*d) ↔ (a,b) = (c,d) ∨ (a,b) = (-c,-d)
    simp only [Prod.mk.injEq,sq_eq_sq_iff_eq_or_eq_neg]
    constructor
    · rintro ⟨ha,hb,h⟩
      rcases ha with ha|ha <;> rcases hb with hb|hb <;> subst a <;> subst b
      · exact Or.inl ⟨rfl,rfl⟩
      · have hz : c*d = 0 := by linear_combination (-1/2 : ℂ) * h
        rcases mul_eq_zero.mp hz with h|h <;> simp [h]
      · have hz : c*d = 0 := by linear_combination (-1/2 : ℂ) * h
        rcases mul_eq_zero.mp hz with h|h <;> simp [h]
      · exact Or.inr ⟨rfl,rfl⟩
    · rintro (⟨ha,hb⟩|⟨ha,hb⟩) <;> subst a <;> subst b <;> simp
  · rintro ⟨a,b⟩ hp ⟨x,y,z⟩ ⟨h,k⟩
    change 2*x*a+z*b = 0 at h
    change 2*y*b+z*a = 0 at k
    change 4*x*y-z^2 = 0
    by_cases ha : a = 0
    · have hb : b ≠ 0 := fun h => hp (Prod.ext ha h)
      apply (mul_eq_zero.mp (show (4*x*y-z^2)*b = 0 by linear_combination 2*x*k - z*h)).resolve_right hb
    exact (mul_eq_zero.mp (show (4*x*y-z^2)*a = 0 by linear_combination 2*y*h - z*k)).resolve_right ha
  · let r := fun p : Plane => p.1 - conj p.2
    let s := fun z : ℂ => (z/2,-conj z/2)
    let H := fun q : ℝ × Plane =>
      (q.2.1 + (q.1 : ℂ) * ((s (r q.2)).1 - q.2.1),
       q.2.2 + (q.1 : ℂ) * ((s (r q.2)).2 - q.2.2))
    let J := fun q : ℝ × ℂ => Complex.exp (q.1 * (Real.pi : ℂ) * Complex.I) * q.2
    have hr (p : Plane) : Complex.normSq (r p) = size p - 2*(p.1*p.2).re := by
      simp [r,size,Complex.normSq_apply]
      ring
    have hs (p : Plane) : 0 ≤ size p + 2*(p.1*p.2).re := by
      have h := Complex.normSq_nonneg (p.1 + conj p.2)
      simp [size,Complex.normSq_apply] at h ⊢
      linarith
    have he (t : ℝ) (p : Plane) : r (H (t,p)) = r p := by
      norm_num [r,H,s,map_ofNat]
      ring
    refine ⟨r,s,H,J,by unfold r; fun_prop,by unfold s; fun_prop,
      by unfold H s r; fun_prop,by unfold J; fun_prop,?_,?_,?_,?_⟩
    · intro z
      refine ⟨?_,?_,?_⟩
      · simp [inside,s]
        nlinarith [sq_nonneg z.re,sq_nonneg z.im]
      · norm_num [r,s,map_ofNat]
        ring
      · simp [s,neg_div]
    · intro p
      simp [r,H,s]
      ring
    · intro t ht p hp
      have h : (p.1*p.2).re ≤ 0 := hp
      refine ⟨?_,?_,he t p,by rw [hr]; linarith,?_⟩
      · have e : ((H (t,p)).1 * (H (t,p)).2).re =
            (p.1*p.2).re - t*(2-t)*(size p+2*(p.1*p.2).re)/4 := by
          simp [H,s,r,size,Complex.normSq_apply]
          ring
        unfold inside
        rw [e]
        exact sub_nonpos.mpr (h.trans (div_nonneg (mul_nonneg
          (mul_nonneg ht.1 (by linarith [ht.2])) (hs p)) (by norm_num)))
      · simp [H,s,r]
        constructor <;> ring
      · rw [← he t p,hr]
        linarith [hs (H (t,p))]
    · intro z
      simp [J,Complex.exp_pi_mul_I,Complex.norm_exp]
