import OMAStatements.S_mo_111199
import Mathlib

/-!
Write a = zeta(s), b = zeta(1-s) and u = a / conj(b). Since zeta commutes with conjugation,
g_+ = conj(u) + u and g_- = conj(u) - u, and the functional equation a = chi(s) b gives
|u| = |chi(s)|. Everything then follows from elementary identities on u; for the symmetry
s -> 1-s the two vanishing conditions become the same polynomial identity in a, b and their
conjugates, and on the critical line conj(s) = 1 - s so g_- = 1 - 1 = 0.
-/

open ComplexConjugate in
theorem OMA.solution : type_of% @OMA.S_mo_111199.main := by
  intro s hs hb
  have hc1 : riemannZeta (conj s) = conj (riemannZeta s) := riemannZeta_conj s
  have e0 : (1 : ℂ) - conj s = conj (1 - s) := by rw [map_sub, map_one]
  have hc2 : riemannZeta (1 - conj s) = conj (riemannZeta (1 - s)) := by
    rw [e0, riemannZeta_conj]
  have hcb : conj (riemannZeta (1 - s)) ≠ 0 := (map_ne_zero _).2 hb
  have hfe : riemannZeta s = 2 * (2 * (Real.pi : ℂ)) ^ (-(1 - s)) * Complex.Gamma (1 - s) *
      Complex.cos (Real.pi * (1 - s) / 2) * riemannZeta (1 - s) := by
    have h := riemannZeta_one_sub (s := 1 - s)
      (fun n h => hs (n + 1) (by rw [Nat.cast_add, Nat.cast_one]; linear_combination -h))
      (fun h => hs 0 (by rw [Nat.cast_zero]; linear_combination -h))
    rw [sub_sub_cancel] at h
    exact h
  have hcos : Complex.cos (Real.pi * (1 - s) / 2) = Complex.sin (Real.pi * s / 2) := by
    rw [← Complex.cos_pi_div_two_sub]
    congr 1
    ring
  have h2 : (2 * (Real.pi : ℂ)) ^ (-(1 - s)) = (2 : ℂ) ^ (s - 1) * (Real.pi : ℂ) ^ (s - 1) := by
    rw [neg_sub, ← Complex.ofReal_ofNat,
      Complex.mul_cpow_ofReal_nonneg (by norm_num) Real.pi_pos.le]
  have h3 : (2 : ℂ) ^ s = 2 * (2 : ℂ) ^ (s - 1) := by
    have h := Complex.cpow_add (x := (2 : ℂ)) 1 (s - 1) two_ne_zero
    have e : (1 : ℂ) + (s - 1) = s := by ring
    rw [e, Complex.cpow_one] at h
    exact h
  have hchi : riemannZeta s = OMA.S_mo_111199.chi s * riemannZeta (1 - s) := by
    rw [hfe]
    unfold OMA.S_mo_111199.chi
    rw [hcos, h2, h3]
    ring
  obtain ⟨u, hu⟩ : ∃ u : ℂ, u = riemannZeta s / conj (riemannZeta (1 - s)) := ⟨_, rfl⟩
  have hP : OMA.S_mo_111199.gPlus s = conj u + u := by
    rw [hu, map_div₀, Complex.conj_conj]
    unfold OMA.S_mo_111199.gPlus
    rw [hc1, hc2]
  have hM : OMA.S_mo_111199.gMinus s = conj u - u := by
    rw [hu, map_div₀, Complex.conj_conj]
    unfold OMA.S_mo_111199.gMinus
    rw [hc1, hc2]
  have hnu : ‖u‖ = ‖OMA.S_mo_111199.chi s‖ := by
    rw [hu, hchi, norm_div, norm_mul, Complex.norm_conj, mul_div_assoc,
      div_self (norm_ne_zero_iff.2 hb), mul_one]
  have hnP : ‖conj u + u‖ = 2 * |u.re| := by
    rw [add_comm, Complex.add_conj, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_two]
  refine ⟨⟨?_, ?_, ?_⟩, ?_, ⟨?_, ?_⟩, ?_, ?_⟩
  · rw [hP]
    simp
  · rw [hM]
    simp
  · rw [hP, hM, ← hnu]
    simp only [Complex.sq_norm, Complex.normSq_apply, Complex.add_re, Complex.add_im,
      Complex.sub_re, Complex.sub_im, Complex.conj_re, Complex.conj_im]
    ring
  · rw [hP, hM, ← hnu, hnP, sub_eq_zero, Complex.conj_eq_iff_im, ← Complex.abs_re_eq_norm]
    constructor <;> intro h <;> linarith
  · unfold OMA.S_mo_111199.gPlus
    rw [Complex.conj_conj]
    exact add_comm _ _
  · unfold OMA.S_mo_111199.gMinus
    rw [Complex.conj_conj]
    ring
  · intro ha
    have hca : conj (riemannZeta s) ≠ 0 := (map_ne_zero _).2 ha
    have e1 : (1 : ℂ) - conj (1 - s) = conj s := by rw [map_sub, map_one, sub_sub_cancel]
    have gM1 : OMA.S_mo_111199.gMinus (1 - s) =
        conj (riemannZeta (1 - s)) / riemannZeta s - riemannZeta (1 - s) / conj (riemannZeta s) := by
      unfold OMA.S_mo_111199.gMinus
      rw [e1, sub_sub_cancel, riemannZeta_conj, riemannZeta_conj]
    have gP1 : OMA.S_mo_111199.gPlus (1 - s) =
        conj (riemannZeta (1 - s)) / riemannZeta s + riemannZeta (1 - s) / conj (riemannZeta s) := by
      unfold OMA.S_mo_111199.gPlus
      rw [e1, sub_sub_cancel, riemannZeta_conj, riemannZeta_conj]
    have gM0 : OMA.S_mo_111199.gMinus s =
        conj (riemannZeta s) / riemannZeta (1 - s) - riemannZeta s / conj (riemannZeta (1 - s)) := by
      unfold OMA.S_mo_111199.gMinus
      rw [hc1, hc2]
    have gP0 : OMA.S_mo_111199.gPlus s =
        conj (riemannZeta s) / riemannZeta (1 - s) + riemannZeta s / conj (riemannZeta (1 - s)) := by
      unfold OMA.S_mo_111199.gPlus
      rw [hc1, hc2]
    constructor
    · rw [gM1, gM0, sub_eq_zero, sub_eq_zero, div_eq_div_iff ha hca, div_eq_div_iff hb hcb]
      constructor <;> intro h <;> linear_combination h
    · rw [gP1, gP0, add_eq_zero_iff_eq_neg, add_eq_zero_iff_eq_neg, ← neg_div, ← neg_div,
        div_eq_div_iff ha hca, div_eq_div_iff hb hcb]
      constructor <;> intro h <;> linear_combination h
  · intro hre
    have e : conj s = 1 - s :=
      Complex.ext (by rw [Complex.conj_re, Complex.sub_re, Complex.one_re, hre]; norm_num)
        (by rw [Complex.conj_im, Complex.sub_im, Complex.one_im, zero_sub])
    have ha : riemannZeta s ≠ 0 := fun h0 => hb (by rw [← e, riemannZeta_conj, h0, map_zero])
    unfold OMA.S_mo_111199.gMinus
    rw [e, sub_sub_cancel, div_self hb, div_self ha, sub_self]
