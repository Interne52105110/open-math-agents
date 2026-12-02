import OMAStatements.S_mo_406553
import Mathlib

/-!
Take g = g1 = diag(e^(z conj w), e^(-z conj w)) and g2 = diag(e^(conj z w), e^(-conj z w)); then
g2 g^(-1) is diagonal with entries e^(±a) for a purely imaginary a, hence special unitary. If a
holomorphic h were equivalent to g, then h = U g with U unitary, so the first column of h has
squared norm e^(2 Re(z conj w)). On the line w = -z this is e^(-2|z|^2) <= 1, so the two entries
of that column are bounded entire functions of z, hence constant by Liouville's theorem; but the
squared norm of the column is 1 at z = 0 and e^(-2) at z = 1, a contradiction.
-/

private lemma mo_406553_m22 (a b c d a' b' c' d' : ℂ) (h1 : a = a') (h2 : b = b')
    (h3 : c = c') (h4 : d = d') :
    (!![a, b; c, d] : Matrix (Fin 2) (Fin 2) ℂ) = !![a', b'; c', d'] := by
  rw [h1, h2, h3, h4]

open ComplexConjugate in
private lemma mo_406553_unitary (a : ℂ) (ha : conj a = -a) :
    (!![Complex.exp a, 0; 0, Complex.exp (-a)] : Matrix (Fin 2) (Fin 2) ℂ)
      ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ := by
  rw [Matrix.mem_specialUnitaryGroup_iff, Matrix.mem_unitaryGroup_iff]
  have hs1 : star (Complex.exp a) = Complex.exp (-a) := by
    rw [← starRingEnd_apply, ← Complex.exp_conj, ha]
  have hs2 : star (Complex.exp (-a)) = Complex.exp a := by
    rw [← starRingEnd_apply, ← Complex.exp_conj, map_neg, ha, neg_neg]
  have hstar : star (!![Complex.exp a, 0; 0, Complex.exp (-a)] : Matrix (Fin 2) (Fin 2) ℂ)
      = !![Complex.exp (-a), 0; 0, Complex.exp a] :=
    (Matrix.eta_fin_two _).trans
      (mo_406553_m22 _ _ _ _ _ _ _ _ hs1 (star_zero ℂ) (star_zero ℂ) hs2)
  have he : Complex.exp a * Complex.exp (-a) = 1 := by
    rw [← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
  constructor
  · rw [hstar, Matrix.mul_fin_two, Matrix.one_fin_two]
    exact mo_406553_m22 _ _ _ _ _ _ _ _ (by linear_combination he) (by ring) (by ring)
      (by linear_combination he)
  · rw [Matrix.det_fin_two_of]
    linear_combination he

open ComplexConjugate in
theorem OMA.solution : type_of% @OMA.S_mo_406553.main := by
  obtain ⟨E, hE⟩ : ∃ E : ℂ → Matrix.SpecialLinearGroup (Fin 2) ℂ,
      ∀ c, (E c : Matrix (Fin 2) (Fin 2) ℂ) = !![Complex.exp c, 0; 0, Complex.exp (-c)] :=
    ⟨fun c => ⟨!![Complex.exp c, 0; 0, Complex.exp (-c)], by
      rw [Matrix.det_fin_two_of, mul_zero, sub_zero, ← Complex.exp_add, add_neg_cancel,
        Complex.exp_zero]⟩, fun _ => rfl⟩
  have hmul : ∀ b c : ℂ, E b = E (b - c) * E c := by
    intro b c
    apply Subtype.ext
    rw [Matrix.SpecialLinearGroup.coe_mul, hE, hE, hE, Matrix.mul_fin_two]
    have e1 : Complex.exp (b - c) * Complex.exp c = Complex.exp b := by
      rw [← Complex.exp_add, sub_add_cancel]
    have e2 : Complex.exp (-(b - c)) * Complex.exp (-c) = Complex.exp (-b) := by
      rw [← Complex.exp_add]
      congr 1
      ring
    exact mo_406553_m22 _ _ _ _ _ _ _ _ (by linear_combination -e1) (by ring) (by ring)
      (by linear_combination -e2)
  have hfun : ∀ f : ℂ → ℂ, Differentiable ℂ f → ∀ i j : Fin 2,
      Differentiable ℂ (fun z => (E (f z) : Matrix (Fin 2) (Fin 2) ℂ) i j) := by
    intro f hf i j
    have e : (fun z => (E (f z) : Matrix (Fin 2) (Fin 2) ℂ) i j) = fun z =>
        (!![Complex.exp (f z), 0; 0, Complex.exp (-(f z))] : Matrix (Fin 2) (Fin 2) ℂ) i j :=
      funext (fun z => by rw [hE])
    rw [e]
    fin_cases i <;> fin_cases j
    · exact hf.cexp
    · exact differentiable_const 0
    · exact differentiable_const 0
    · exact hf.neg.cexp
  refine ⟨fun p => E (p.1 * conj p.2), fun p => E (p.1 * conj p.2),
    fun p => E (conj p.1 * p.2), ?_, ?_, ?_, ?_, ?_⟩
  · intro p
    rw [mul_inv_cancel, Matrix.SpecialLinearGroup.coe_one]
    exact one_mem _
  · intro p
    show ((E (conj p.1 * p.2) * (E (p.1 * conj p.2))⁻¹ : Matrix.SpecialLinearGroup (Fin 2) ℂ) :
      Matrix (Fin 2) (Fin 2) ℂ) ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ
    rw [hmul (conj p.1 * p.2) (p.1 * conj p.2), mul_inv_cancel_right, hE]
    exact mo_406553_unitary _ (by simp only [map_sub, map_mul, starRingEnd_self_apply]; ring)
  · intro w i j
    exact hfun (fun z => z * conj w) (differentiable_id.mul_const _) i j
  · intro z i j
    exact hfun (fun w => conj z * w) (differentiable_id.const_mul _) i j
  · rintro ⟨h, hd, hU⟩
    have hcol : ∀ z w : ℂ, ‖(h (z, w) : Matrix (Fin 2) (Fin 2) ℂ) 0 0‖ ^ 2
        + ‖(h (z, w) : Matrix (Fin 2) (Fin 2) ℂ) 1 0‖ ^ 2
        = Real.exp ((z * conj w).re + (z * conj w).re) := by
      intro z w
      have hUm : ((h (z, w) * (E (z * conj w))⁻¹ : Matrix.SpecialLinearGroup (Fin 2) ℂ) :
          Matrix (Fin 2) (Fin 2) ℂ) ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ := hU (z, w)
      obtain ⟨U, hUdef⟩ : ∃ U : Matrix.SpecialLinearGroup (Fin 2) ℂ,
          U = h (z, w) * (E (z * conj w))⁻¹ := ⟨_, rfl⟩
      rw [← hUdef] at hUm
      have hh : h (z, w) = U * E (z * conj w) := by rw [hUdef, inv_mul_cancel_right]
      have hun := Matrix.mem_unitaryGroup_iff'.mp (Matrix.mem_specialUnitaryGroup_iff.mp hUm).1
      have h00 := congrFun (congrFun hun 0) 0
      rw [Matrix.mul_apply, Fin.sum_univ_two] at h00
      have h00' : conj ((U : Matrix (Fin 2) (Fin 2) ℂ) 0 0) * (U : Matrix (Fin 2) (Fin 2) ℂ) 0 0
          + conj ((U : Matrix (Fin 2) (Fin 2) ℂ) 1 0) * (U : Matrix (Fin 2) (Fin 2) ℂ) 1 0
          = 1 := h00
      rw [Complex.conj_mul', Complex.conj_mul'] at h00'
      have hreal : ‖(U : Matrix (Fin 2) (Fin 2) ℂ) 0 0‖ ^ 2
          + ‖(U : Matrix (Fin 2) (Fin 2) ℂ) 1 0‖ ^ 2 = 1 := by exact_mod_cast h00'
      have hm : (h (z, w) : Matrix (Fin 2) (Fin 2) ℂ) = (U : Matrix (Fin 2) (Fin 2) ℂ) *
          !![Complex.exp (z * conj w), 0; 0, Complex.exp (-(z * conj w))] := by
        rw [hh, Matrix.SpecialLinearGroup.coe_mul, hE]
      have e0 : (h (z, w) : Matrix (Fin 2) (Fin 2) ℂ) 0 0
          = (U : Matrix (Fin 2) (Fin 2) ℂ) 0 0 * Complex.exp (z * conj w) := by
        rw [hm, Matrix.mul_apply, Fin.sum_univ_two]
        show (U : Matrix (Fin 2) (Fin 2) ℂ) 0 0 * Complex.exp (z * conj w)
          + (U : Matrix (Fin 2) (Fin 2) ℂ) 0 1 * 0
          = (U : Matrix (Fin 2) (Fin 2) ℂ) 0 0 * Complex.exp (z * conj w)
        ring
      have e1 : (h (z, w) : Matrix (Fin 2) (Fin 2) ℂ) 1 0
          = (U : Matrix (Fin 2) (Fin 2) ℂ) 1 0 * Complex.exp (z * conj w) := by
        rw [hm, Matrix.mul_apply, Fin.sum_univ_two]
        show (U : Matrix (Fin 2) (Fin 2) ℂ) 1 0 * Complex.exp (z * conj w)
          + (U : Matrix (Fin 2) (Fin 2) ℂ) 1 1 * 0
          = (U : Matrix (Fin 2) (Fin 2) ℂ) 1 0 * Complex.exp (z * conj w)
        ring
      rw [e0, e1, norm_mul, norm_mul, Complex.norm_exp, Real.exp_add]
      linear_combination (Real.exp (z * conj w).re) ^ 2 * hreal
    have hneg : ∀ z : ℂ, (z * conj (-z)).re = -Complex.normSq z := by
      intro z
      rw [map_neg, mul_neg, Complex.neg_re, Complex.mul_conj, Complex.ofReal_re]
    have hsum : ∀ z : ℂ, ‖(h (z, -z) : Matrix (Fin 2) (Fin 2) ℂ) 0 0‖ ^ 2
        + ‖(h (z, -z) : Matrix (Fin 2) (Fin 2) ℂ) 1 0‖ ^ 2
        = Real.exp (-(Complex.normSq z + Complex.normSq z)) := by
      intro z
      rw [hcol z (-z), hneg z]
      congr 1
      ring
    have hle : ∀ z : ℂ, Real.exp (-(Complex.normSq z + Complex.normSq z)) ≤ 1 := by
      intro z
      rw [Real.exp_le_one_iff]
      have h1 := Complex.normSq_nonneg z
      linarith
    have hb0 : ∀ z : ℂ, ‖(h (z, -z) : Matrix (Fin 2) (Fin 2) ℂ) 0 0‖ ≤ 1 := by
      intro z
      have h1 := hsum z
      have h2 := hle z
      have h3 := sq_nonneg ‖(h (z, -z) : Matrix (Fin 2) (Fin 2) ℂ) 1 0‖
      by_contra hc
      have hc' := not_le.mp hc
      nlinarith
    have hb1 : ∀ z : ℂ, ‖(h (z, -z) : Matrix (Fin 2) (Fin 2) ℂ) 1 0‖ ≤ 1 := by
      intro z
      have h1 := hsum z
      have h2 := hle z
      have h3 := sq_nonneg ‖(h (z, -z) : Matrix (Fin 2) (Fin 2) ℂ) 0 0‖
      by_contra hc
      have hc' := not_le.mp hc
      nlinarith
    have hline : Differentiable ℂ (fun z : ℂ => (z, -z)) :=
      differentiable_id.prodMk differentiable_id.neg
    have hc0 : ∀ z : ℂ, (h (z, -z) : Matrix (Fin 2) (Fin 2) ℂ) 0 0
        = (h (0, -0) : Matrix (Fin 2) (Fin 2) ℂ) 0 0 := fun z =>
      Differentiable.apply_eq_apply_of_bounded
        (f := fun z : ℂ => (h (z, -z) : Matrix (Fin 2) (Fin 2) ℂ) 0 0)
        ((hd 0 0).comp hline)
        (isBounded_iff_forall_norm_le.mpr ⟨1, by rintro _ ⟨y, rfl⟩; exact hb0 y⟩) z 0
    have hc1 : ∀ z : ℂ, (h (z, -z) : Matrix (Fin 2) (Fin 2) ℂ) 1 0
        = (h (0, -0) : Matrix (Fin 2) (Fin 2) ℂ) 1 0 := fun z =>
      Differentiable.apply_eq_apply_of_bounded
        (f := fun z : ℂ => (h (z, -z) : Matrix (Fin 2) (Fin 2) ℂ) 1 0)
        ((hd 1 0).comp hline)
        (isBounded_iff_forall_norm_le.mpr ⟨1, by rintro _ ⟨y, rfl⟩; exact hb1 y⟩) z 0
    have h0 := hsum 0
    have h1 := hsum 1
    rw [hc0 1, hc1 1] at h1
    have h01 := h0.symm.trans h1
    rw [Real.exp_eq_exp, Complex.normSq_zero, Complex.normSq_one] at h01
    norm_num at h01
