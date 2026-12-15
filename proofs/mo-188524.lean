import OMAStatements.S_mo_188524
import Mathlib

/-!
Shear the standard structure by a symmetric matrix with entries in a
transcendental parameter. The image of any integral row starting with
a nonzero pair has three rationally independent coordinates. This rules
out the two-row blocks required by an integral intertwiner.
-/

open OMA.S_mo_188524 Matrix Polynomial in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_188524.main) := by
  intro h
  let t := liouvilleNumber 2
  have ht : Transcendental ℤ t := transcendental_liouvilleNumber le_rfl
  have coeffs (a b c d : ℤ)
      (e : (a : ℝ) + b * t + c * t^2 + d * t^4 = 0) :
      b = 0 ∧ c = 0 ∧ d = 0 := by
    have ep : C a + C b * X + C c * X^2 + C d * X^4 = (0 : ℤ[X]) := by
      apply (transcendental_iff_injective.mp ht)
      simpa using e
    have get (i : ℤ) : a + b*i + c*i^2 + d*i^4 = 0 := by
      simpa using congrArg (eval i) ep
    have e0 := get 0
    have e1 := get 1
    have e2 := get 2
    have en := get (-1)
    constructor
    · linarith
    constructor <;> linarith
  let D := 1 + t^2 + t^4
  let J : Matrix (Fin 4) (Fin 4) ℝ :=
    !![t, t^2, D, 0; t^2, -t, 0, D; -1, 0, -t, -(t^2); 0, -1, -(t^2), t]
  let H : Matrix (Fin 4) (Fin 4) ℤ :=
    !![0, 0, -1, 0; 0, 0, 0, -1; 1, 0, 0, 0; 0, 1, 0, 0]
  have hj : complexStructure J := by
    unfold complexStructure
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [mul_apply, Fin.sum_univ_succ, show (2 : Fin 3).succ = (3 : Fin 4) from rfl, J, D, Matrix.one_apply] <;> ring
  have hp : polarizable J := by
    refine ⟨H, by decide, ?_, ?_⟩
    · ext i j
      fin_cases i <;> fin_cases j <;> norm_num [mul_apply, Fin.sum_univ_succ, show (2 : Fin 3).succ = (3 : Fin 4) from rfl, J, H, D] <;> ring
    · intro x hx
      have pos : 0 < (x 0 + t*x 2 + t^2*x 3)^2 + (x 1 + t^2*x 2 - t*x 3)^2 +
          x 2 ^ 2 + x 3 ^ 2 := by
        by_contra! hn
        have h2 : x 2 = 0 := by nlinarith [sq_nonneg (x 0 + t*x 2 + t^2*x 3), sq_nonneg (x 1 + t^2*x 2 - t*x 3), sq_nonneg (x 3)]
        have h3 : x 3 = 0 := by nlinarith [sq_nonneg (x 0 + t*x 2 + t^2*x 3), sq_nonneg (x 1 + t^2*x 2 - t*x 3), sq_nonneg (x 2)]
        simp [h2, h3] at hn
        apply hx
        funext i
        fin_cases i <;> simp [h2, h3] <;> nlinarith [sq_nonneg (x 0), sq_nonneg (x 1)]
      convert pos using 1
      norm_num [dotProduct, mulVec, mul_apply, Fin.sum_univ_succ, show (2 : Fin 3).succ = (3 : Fin 4) from rfl, J, H, D]
      ring
  have obstruction (p q r s k l m z P Q Z : ℤ) (a b : ℝ)
      (hk : k ≠ 0)
      (e₁ : (p : ℝ)*t + q*t^2 - r = a*p + b*P)
      (e₂ : (p : ℝ)*t^2 - q*t - s = a*q + b*Q)
      (e₃ : (k : ℝ)*D + l*t + m*t^2 = a*z + b*Z) :
      p = 0 ∧ q = 0 := by
    by_contra hn
    obtain ⟨u,v,w,ha,hb,hc⟩ : ∃ u v w : ℤ, u*p+v*q+w*z = 0 ∧
        u*P+v*Q+w*Z = 0 ∧ ¬ (u = 0 ∧ v = 0 ∧ w = 0) := by
      by_cases he : p*Q-q*P = 0
      · refine ⟨-q,p,0,by ring,by linear_combination he,?_⟩
        simp only [neg_eq_zero, and_true]
        exact fun hq => hn ⟨hq.2,hq.1⟩
      · exact ⟨q*Z-z*Q,z*P-p*Z,p*Q-q*P,by ring,by ring,fun hh => he hh.2.2⟩
    have har : (u : ℝ)*p+v*q+w*z = 0 := by exact_mod_cast ha
    have hbr : (u : ℝ)*P+v*Q+w*Z = 0 := by exact_mod_cast hb
    obtain ⟨e,f,g⟩ := coeffs (-u*r-v*s+w*k) (u*p-v*q+w*l) (u*q+v*p+w*(k+m)) (w*k) (by
      push_cast
      unfold D at e₃
      linear_combination (u : ℝ)*e₁ + (v : ℝ)*e₂ + (w : ℝ)*e₃ + a*har + b*hbr)
    have hw := (mul_eq_zero.mp g).resolve_right hk
    subst w
    have hn' : p^2 + q^2 ≠ 0 := by
      intro he
      exact hn ⟨by nlinarith [sq_nonneg q], by nlinarith [sq_nonneg p]⟩
    apply hc
    exact ⟨(mul_eq_zero.mp (show u*(p^2+q^2) = 0 by linear_combination p*e+q*f)).resolve_right hn',
      (mul_eq_zero.mp (show v*(p^2+q^2) = 0 by linear_combination p*f-q*e)).resolve_right hn',rfl⟩
  obtain ⟨K,L,_,_,S,T,_,hi,he,_⟩ := h J hj hp
  have row (x y : Fin 4 → ℤ) (a b : ℝ)
      (e : ∀ j, (∑ i, (x i : ℝ)*J i j) = a*x j + b*y j) : x 0 = 0 := by
    by_contra hn
    apply hn
    apply (obstruction (x 0) (x 1) (x 2) (x 3) (x 0) (-x 2) (-x 3)
      (x 2) (y 0) (y 1) (y 2) a b hn ?_ ?_ ?_).1
    · have h0 := e 0
      norm_num [Fin.sum_univ_succ, show (2 : Fin 3).succ = (3 : Fin 4) from rfl,J] at h0
      linear_combination h0
    · have h1 := e 1
      norm_num [Fin.sum_univ_succ, show (2 : Fin 3).succ = (3 : Fin 4) from rfl,J] at h1
      linear_combination h1
    · have h2 := e 2
      norm_num [Fin.sum_univ_succ, show (2 : Fin 3).succ = (3 : Fin 4) from rfl,J] at h2
      change (x 0 : ℝ)*D + (x 1 * (0 : ℝ) + (x 2 * (-t) + x 3 * (-(t^2)))) =
        a*x 2 + b*y 2 at h2
      push_cast
      linear_combination h2
  have pair (x : Fin 2 → Fin 4 → ℤ) (A : Matrix (Fin 2) (Fin 2) ℝ)
      (e : ∀ i j, (∑ k, (x i k : ℝ)*J k j) = A i 0*x 0 j + A i 1*x 1 j) :
      ∀ i, x i 0 = 0 := by
    intro i
    fin_cases i
    · exact row (x 0) (x 1) (A 0 0) (A 0 1) (e 0)
    · exact row (x 1) (x 0) (A 1 1) (A 1 0) (fun j => (e 1 j).trans (add_comm _ _))
  have vanish (i) : S i (.inl 0) = 0 := by
    rcases i with ((i|i)|(i|i))
    · refine pair (fun k j => S (.inl (.inl k)) (.inl j)) K ?_ i
      intro k j
      simpa [mul_apply, doubled, Fintype.sum_sum_type, Fin.sum_univ_two, add_comm] using
        congrArg (fun M : Matrix ((Fin 2 ⊕ Fin 2) ⊕ (Fin 2 ⊕ Fin 2)) (Fin 4 ⊕ Fin 4) ℝ => M (Sum.inl (Sum.inl k)) (Sum.inl j)) he
    · refine pair (fun k j => S (.inl (.inr k)) (.inl j)) L ?_ i
      intro k j
      simpa [mul_apply, doubled, Fintype.sum_sum_type, Fin.sum_univ_two, add_comm] using
        congrArg (fun M : Matrix ((Fin 2 ⊕ Fin 2) ⊕ (Fin 2 ⊕ Fin 2)) (Fin 4 ⊕ Fin 4) ℝ => M (Sum.inl (Sum.inr k)) (Sum.inl j)) he
    · refine pair (fun k j => S (.inr (.inl k)) (.inl j)) (-K.transpose) ?_ i
      intro k j
      simpa [mul_apply, doubled, Fintype.sum_sum_type, Fin.sum_univ_two, add_comm] using
        congrArg (fun M : Matrix ((Fin 2 ⊕ Fin 2) ⊕ (Fin 2 ⊕ Fin 2)) (Fin 4 ⊕ Fin 4) ℝ => M (Sum.inr (Sum.inl k)) (Sum.inl j)) he
    · refine pair (fun k j => S (.inr (.inr k)) (.inl j)) (-L.transpose) ?_ i
      intro k j
      simpa [mul_apply, doubled, Fintype.sum_sum_type, Fin.sum_univ_two, add_comm] using
        congrArg (fun M : Matrix ((Fin 2 ⊕ Fin 2) ⊕ (Fin 2 ⊕ Fin 2)) (Fin 4 ⊕ Fin 4) ℝ => M (Sum.inr (Sum.inr k)) (Sum.inl j)) he
  have bad := congrArg (fun M : Matrix (Fin 4 ⊕ Fin 4) (Fin 4 ⊕ Fin 4) ℤ => M (Sum.inl 0) (Sum.inl 0)) hi
  simp [mul_apply, vanish] at bad
