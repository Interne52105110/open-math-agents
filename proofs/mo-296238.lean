import OMAStatements.S_mo_296238
import Mathlib

/-!
Bound each deficit below by one half. Apply the mean value theorem
to the derivative and to the conserved energy, then use a scaled sine.
-/

theorem OMA.solution : type_of% @OMA.S_mo_296238.main := by
  have bounds (n : ℕ) (h : 2 ≤ n) : 0 < (n : ℚ)⁻¹ ∧ (n : ℚ)⁻¹ ≤ 1 / 2 := by
    have hn : (2 : ℚ) ≤ n := by exact_mod_cast h
    exact ⟨by positivity, by rw [← one_div]; exact one_div_le_one_div_of_le (by norm_num) hn⟩
  refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_⟩
  · intro n hn
    dsimp only
    obtain ⟨a,b⟩ := bounds n hn
    refine ⟨by linarith, ?_⟩
    rintro ⟨N,hN,e⟩
    by_cases h : N = 1
    · subst N
      norm_num at e
      linarith
    have t := (bounds N (by omega)).2
    rw [div_eq_mul_inv] at e
    linarith
  · intro p q hp hq
    dsimp only
    have a := (bounds p hp).1
    have b := (bounds q hq).1
    refine ⟨by linarith, ?_, ?_⟩
    · rintro ⟨N,hN,hpN,hqN,e⟩
      have h : (0 : ℚ) < N := by positivity
      have aux (n : ℕ) (hn : 2 ≤ n) (hd : n ∣ N) :
          1 ≤ (n : ℚ)⁻¹ * N ∧ ((n : ℚ)⁻¹ * N = 1 → N = n) := by
        have hn' : (0 : ℚ) < n := by positivity
        rw [inv_mul_eq_div, le_div_iff₀ hn', div_eq_iff hn'.ne', one_mul]
        exact ⟨by exact_mod_cast Nat.le_of_dvd hN hd, fun he => by exact_mod_cast he⟩
      obtain ⟨u,v⟩ := aux p hp hpN
      obtain ⟨w,z⟩ := aux q hq hqN
      rw [eq_div_iff h.ne'] at e
      exact (v (by linarith)).symm.trans (z (by linarith))
    · rintro rfl
      refine ⟨p, by omega, dvd_refl _, dvd_refl _, ?_⟩
      rw [div_eq_mul_inv]
      ring
  · intro g L hL he
    have est : (L.length : ℚ) / 2 ≤ (L.map fun n : ℕ => (1 : ℚ) - (n : ℚ)⁻¹).sum := by
      clear he
      induction L with
      | nil => simp
      | cons n l ih =>
        simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one]
        linarith [(bounds n (hL n (by simp))).2, ih (fun i hi => hL i (by simp [hi]))]
    have hg : (g : ℚ) < 1 := by linarith [Nat.cast_nonneg (α := ℚ) L.length]
    have hl : (L.length : ℚ) < 4 := by linarith [Nat.cast_nonneg (α := ℚ) g]
    norm_cast at hg hl
    omega
  · intro L K p q f f' f'' hL hp hq d h0 h1 pos a b
    have d' (r) (hr : r ∈ Set.Icc 0 L) := (d r hr).2.1
    obtain ⟨c,hc,ec⟩ := exists_hasDerivAt_eq_slope f' f'' hL
      (fun r hr => (d' r hr).continuousAt.continuousWithinAt)
      (fun r hr => d' r (Set.Ioo_subset_Icc_self hr))
    have ap : 0 < (p : ℝ)⁻¹ := by positivity
    have aq : 0 < (q : ℝ)⁻¹ := by positivity
    constructor
    · rw [b,a,sub_zero] at ec
      have neg : f'' c < 0 := ec.trans_lt (div_neg_of_neg_of_pos (by linarith) hL)
      by_contra! h
      linarith [(d c (Set.Ioo_subset_Icc_self hc)).2.2, mul_nonpos_of_nonpos_of_nonneg h (pos c hc).le]
    let E := fun r => f' r ^ 2 + K * f r ^ 2
    have de (r) (hr : r ∈ Set.Icc 0 L) : HasDerivAt E 0 r := by
      obtain ⟨u,v,w⟩ := d r hr
      have t := (v.pow 2).add ((u.pow 2).const_mul K)
      have z : ∀ y : ℝ, HasDerivAt E y r → y = 0 → HasDerivAt E 0 r := by
        rintro y hy rfl
        exact hy
      refine z _ t ?_
      norm_num
      rw [eq_neg_of_add_eq_zero_left w]
      ring
    obtain ⟨_,_,e⟩ := exists_hasDerivAt_eq_slope E (fun _ => 0) hL
      (fun r hr => (de r hr).continuousAt.continuousWithinAt)
      (fun r hr => de r (Set.Ioo_subset_Icc_self hr))
    rw [eq_div_iff (sub_ne_zero.mpr hL.ne')] at e
    simp only [E, h0, h1, a, b, neg_sq, zero_pow (by decide : 2 ≠ 0), mul_zero, add_zero, zero_mul] at e
    have eq : (p : ℝ)⁻¹ = (q : ℝ)⁻¹ := by nlinarith
    exact_mod_cast inv_injective eq
  · intro K p hK hp
    let s := Real.sqrt K
    have hs : 0 < s := Real.sqrt_pos.mpr hK
    have sq : s ^ 2 = K := Real.sq_sqrt hK.le
    have hπ := Real.pi_pos
    refine ⟨Real.pi / s, fun r => Real.sin (s*r) / s / p,
      fun r => Real.cos (s*r) / p, fun r => -Real.sin (s*r) * s / p,
      by positivity, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro r _
      have t : HasDerivAt (fun x => s*x) s r := by
        simpa using (hasDerivAt_id' r).const_mul s
      refine ⟨?_, t.cos.div_const _, ?_⟩
      · simpa [mul_div_cancel_right₀ _ hs.ne'] using (t.sin.div_const s).div_const (p : ℝ)
      · rw [← sq]
        field_simp
        ring
    · simp
    · simp [mul_div_cancel₀ _ hs.ne']
    · intro r hr
      have h := Real.sin_pos_of_pos_of_lt_pi (mul_pos hs hr.1)
        (by rw [mul_comm]; exact (lt_div_iff₀ hs).mp hr.2)
      positivity
    · simp
    · simp [mul_div_cancel₀ _ hs.ne', neg_div, one_div]
