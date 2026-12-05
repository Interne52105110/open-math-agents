import OMAStatements.S_mo_512936
import Mathlib

/-!
The first two clauses are field identities. For the third, v = (1,1,1): each entry
of the matrix is 0 or s, and the char 2 identities follow from x^2 = s x. For the last
clause, the matrices (1,t,0,1) force q = r = 0 (using t = 1 and some t0 not in {0,1}),
and then (1,0,1,1) forces p = 0.
-/

theorem OMA.solution : type_of% @OMA.S_mo_512936.main := by
  intro K _ _ _
  have h2 : (2 : K) = 0 := CharTwo.two_eq_zero
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro a b c d e f g h v hd1 hd2
    obtain ⟨x, y, z⟩ := v
    have hd3 : (a*e+b*g)*(c*f+d*h) - (a*f+b*h)*(c*e+d*g) = (a*d-b*c)*(e*h-f*g) := by ring
    simp only [OMA.S_mo_512936.act, hd3, Prod.mk.injEq]
    refine ⟨?_, ?_, ?_⟩ <;> field_simp <;> ring
  · intro s a b c d v hs
    obtain ⟨x, y, z⟩ := v
    have hD : s*a*(s*d) - s*b*(s*c) = s^2*(a*d-b*c) := by ring
    simp only [OMA.S_mo_512936.act, hD, Prod.mk.injEq]
    by_cases hdet : a*d-b*c = 0
    · simp [hdet]
    · have hs2 : s^2 ≠ 0 := pow_ne_zero 2 hs
      refine ⟨?_, ?_, ?_⟩ <;> rw [div_eq_div_iff (mul_ne_zero hs2 hdet) hdet] <;> ring
  · refine ⟨(1, 1, 1), fun hv => one_ne_zero (congrArg Prod.fst hv), ?_⟩
    rintro a b c d hdet ⟨s, _, ha, hb, hc, hd⟩
    have hFD : (a^2 + a*b + b^2 - (a*d - b*c)) * (a*d - b*c) = 0 := by
      linear_combination (a*d + s*d - b*c + b*d - d^2) * ha
        + (-a*c + a*d - b*c - s*c - c^2) * hb + (-s*b) * hc + (-s*a) * hd
        + (-s*a*b*c + s*a*b*d - s^2*b*c + a*b*c*d) * h2
    have hGD : (c^2 + c*d + d^2 - (a*d - b*c)) * (a*d - b*c) = 0 := by
      linear_combination (-(c*b + s*b - d*a + d*b - b^2)) * hc
        + (-(-c*a + c*b - d*a - s*a - a^2)) * hd + (s*d) * ha + (s*c) * hb
        - ((-s*c*d*a + s*c*d*b - s^2*d*a + c*d*a*b) + (a*d - b*c)^2) * h2
    have hF := (mul_eq_zero.mp hFD).resolve_right hdet
    have hG := (mul_eq_zero.mp hGD).resolve_right hdet
    simp only [OMA.S_mo_512936.act, Prod.mk.injEq, one_mul]
    refine ⟨?_, ?_, ?_⟩ <;> rw [div_eq_one_iff_eq hdet]
    · linear_combination hF
    · linear_combination (a*c + b*c + b*d) * h2
    · linear_combination hG
  · rintro ⟨⟨p, q, r⟩, hv, h⟩
    have key : ∀ t : K, ∃ s, p + q*t + r*t^2 = s*p ∧ q = s*q ∧ r = s*r := by
      intro t
      obtain ⟨s, hs⟩ := h 1 t 0 1 (by simp)
      have e1 : (p*1^2 + q*1*t + r*t^2)/(1*1 - t*0) = s*p := congrArg Prod.fst hs
      have e2 : (p*(2*1*0) + q*(1*1+t*0) + r*(2*t*1))/(1*1 - t*0) = s*q :=
        congrArg (fun x => x.2.1) hs
      have e3 : (p*0^2 + q*0*1 + r*1^2)/(1*1 - t*0) = s*r := congrArg (fun x => x.2.2) hs
      have hone : (1:K)*1 - t*0 = 1 := by ring
      rw [hone, div_one] at e1 e2 e3
      refine ⟨s, ?_, ?_, ?_⟩
      · linear_combination e1
      · linear_combination e2 - r*t*h2
      · linear_combination e3
    classical
    obtain ⟨t0, ht0⟩ := Infinite.exists_notMem_finset ({0, 1} : Finset K)
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at ht0
    have hrq : r = 0 ∧ q = 0 := by
      obtain ⟨s1, h11, h12, h13⟩ := key 1
      obtain ⟨s0, h01, h02, h03⟩ := key t0
      by_contra hc
      have hs : ∀ s' : K, q = s'*q → r = s'*r → s' = 1 := by
        intro s' hq hr'
        by_contra hne
        apply hc
        have hne' : 1 - s' ≠ 0 := sub_ne_zero.mpr (Ne.symm hne)
        constructor
        · have : (1 - s')*r = 0 := by linear_combination hr'
          exact (mul_eq_zero.mp this).resolve_left hne'
        · have : (1 - s')*q = 0 := by linear_combination hq
          exact (mul_eq_zero.mp this).resolve_left hne'
      rw [hs s1 h12 h13] at h11
      rw [hs s0 h02 h03] at h01
      have hm : r * (t0 * (t0 - 1)) = 0 := by linear_combination h01 - t0 * h11
      have hr0 : r = 0 :=
        (mul_eq_zero.mp hm).resolve_right (mul_ne_zero ht0.1 (sub_ne_zero.mpr ht0.2))
      have hq0 : q = 0 := by linear_combination h11 - hr0
      exact hc ⟨hr0, hq0⟩
    obtain ⟨hr0, hq0⟩ := hrq
    obtain ⟨s, hs⟩ := h 1 0 1 1 (by simp)
    have e3 : (p*1^2 + q*1*1 + r*1^2)/(1*1 - 0*1) = s*r := congrArg (fun x => x.2.2) hs
    have hone : (1:K)*1 - 0*1 = 1 := by ring
    rw [hone, div_one] at e3
    apply hv
    have hp0 : p = 0 := by linear_combination e3 - hq0 - hr0 + s * hr0
    rw [hp0, hq0, hr0]
