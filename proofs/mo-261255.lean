import OMAStatements.S_mo_261255
import Mathlib

/-!
The statement is false.  Write `F` for the Fourier product of a nonempty set `S` of positive
integers and `c = √(C * 2 ^ |S|)`.  Then `F ^ 2 = ∏ (2 + 2 cos (2π j α))` has nonnegative cosine
Fourier coefficients (induction on `S`), which gives, for a fixed `j ∈ S`,
`∫ F ^ 2 cos (2π j α) ≥ (1/2) ∫ F ^ 2`.  On the other hand the pointwise inequality
`(F ^ 2 - c ^ 2) cos ≤ 4 (F - c) ^ 2 + (F ^ 2 + c ^ 2) / 8` and `∫ cos (2π j α) = 0` give
`∫ F ^ 2 cos ≤ (33/8) ∫ F ^ 2 - 8 c ∫ F + (33/8) c ^ 2`.  With `∫ F ^ 2 ≤ c ^ 2` this forces
`∫ F ≤ (31/32) c`, contradicting `∫ F ≥ (99/100) c`.
-/

open MeasureTheory in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_261255.main) := by
  rintro ⟨C, hC, h⟩
  obtain ⟨δ, _, hδ, h2⟩ := h 1 one_pos
  obtain ⟨N, S, hN, hS, hcard, hI2, hI1⟩ := h2 (1 / 100) (by norm_num) 4
  -- linearity of the integral for continuous functions
  have key : ∀ (u v w z : ℝ → ℝ), Continuous u → Continuous v → Continuous w → Continuous z →
      ∀ p q r s t : ℝ,
      (∫ x in (0:ℝ)..1, (p * u x + q * v x + r * w x + s * z x + t)) =
        p * (∫ x in (0:ℝ)..1, u x) + q * (∫ x in (0:ℝ)..1, v x) + r * (∫ x in (0:ℝ)..1, w x)
          + s * (∫ x in (0:ℝ)..1, z x) + t := by
    intro u v w z hu hv hw hz p q r s t
    have i1 : IntervalIntegrable (fun x => p * u x) volume 0 1 :=
      (continuous_const.mul hu).intervalIntegrable 0 1
    have i2 : IntervalIntegrable (fun x => q * v x) volume 0 1 :=
      (continuous_const.mul hv).intervalIntegrable 0 1
    have i3 : IntervalIntegrable (fun x => r * w x) volume 0 1 :=
      (continuous_const.mul hw).intervalIntegrable 0 1
    have i4 : IntervalIntegrable (fun x => s * z x) volume 0 1 :=
      (continuous_const.mul hz).intervalIntegrable 0 1
    have i12 : IntervalIntegrable (fun x => p * u x + q * v x) volume 0 1 :=
      ((continuous_const.mul hu).add (continuous_const.mul hv)).intervalIntegrable 0 1
    have i123 : IntervalIntegrable (fun x => p * u x + q * v x + r * w x) volume 0 1 :=
      (((continuous_const.mul hu).add (continuous_const.mul hv)).add
        (continuous_const.mul hw)).intervalIntegrable 0 1
    have i1234 : IntervalIntegrable (fun x => p * u x + q * v x + r * w x + s * z x) volume 0 1 :=
      ((((continuous_const.mul hu).add (continuous_const.mul hv)).add
        (continuous_const.mul hw)).add (continuous_const.mul hz)).intervalIntegrable 0 1
    have i5 : IntervalIntegrable (fun _ : ℝ => t) volume 0 1 :=
      continuous_const.intervalIntegrable 0 1
    rw [intervalIntegral.integral_add i1234 i5, intervalIntegral.integral_add i123 i4,
      intervalIntegral.integral_add i12 i3, intervalIntegral.integral_add i1 i2,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const]
    simp
  -- the cosines
  obtain ⟨cs, hcs⟩ : ∃ cs : ℕ → ℝ → ℝ,
      ∀ m α, cs m α = Real.cos (2 * Real.pi * (m : ℝ) * α) := ⟨_, fun _ _ => rfl⟩
  have hcsc : ∀ m, Continuous (cs m) := by
    intro m
    have e : cs m = fun α => Real.cos (2 * Real.pi * (m : ℝ) * α) := funext (hcs m)
    rw [e]
    fun_prop
  have hcs0 : ∀ α, cs 0 α = 1 := by
    intro α
    rw [hcs]
    simp
  have hbd : ∀ m α, -1 ≤ cs m α ∧ cs m α ≤ 1 := by
    intro m α
    rw [hcs]
    exact ⟨Real.neg_one_le_cos _, Real.cos_le_one _⟩
  have hprod1 : ∀ i m α, i ≤ m → 2 * cs i α * cs m α = cs (m + i) α + cs (m - i) α := by
    intro i m α him
    simp only [hcs]
    rw [show 2 * Real.pi * ((m + i : ℕ) : ℝ) * α
        = 2 * Real.pi * (m : ℝ) * α + 2 * Real.pi * (i : ℝ) * α by push_cast; ring,
      show 2 * Real.pi * ((m - i : ℕ) : ℝ) * α
        = 2 * Real.pi * (m : ℝ) * α - 2 * Real.pi * (i : ℝ) * α by rw [Nat.cast_sub him]; ring,
      Real.cos_add, Real.cos_sub]
    ring
  have hprod2 : ∀ i m α, m ≤ i → 2 * cs i α * cs m α = cs (m + i) α + cs (i - m) α := by
    intro i m α him
    simp only [hcs]
    rw [show 2 * Real.pi * ((m + i : ℕ) : ℝ) * α
        = 2 * Real.pi * (m : ℝ) * α + 2 * Real.pi * (i : ℝ) * α by push_cast; ring,
      show 2 * Real.pi * ((i - m : ℕ) : ℝ) * α
        = 2 * Real.pi * (i : ℝ) * α - 2 * Real.pi * (m : ℝ) * α by rw [Nat.cast_sub him]; ring,
      Real.cos_add, Real.cos_sub]
    ring
  have hK : ∀ m : ℕ, 0 < m → (∫ α in (0:ℝ)..1, cs m α) = 0 := by
    intro m hm
    have hm' : (0:ℝ) < m := by exact_mod_cast hm
    have hc : (2 * Real.pi * (m : ℝ)) ≠ 0 := (mul_pos (mul_pos two_pos Real.pi_pos) hm').ne'
    have e : (∫ α in (0:ℝ)..1, cs m α)
        = ∫ α in (0:ℝ)..1, Real.cos (2 * Real.pi * (m : ℝ) * α) := by
      simp only [hcs]
    rw [e, intervalIntegral.integral_comp_mul_left Real.cos hc, integral_cos, mul_zero,
      Real.sin_zero, sub_zero,
      show 2 * Real.pi * (m : ℝ) * 1 = ((2 * m : ℕ) : ℝ) * Real.pi by push_cast; ring,
      Real.sin_nat_mul_pi, smul_zero]
  -- the products
  obtain ⟨G, hG⟩ : ∃ G : Finset ℕ → ℝ → ℝ,
      ∀ T α, G T α = ∏ i ∈ T, (2 + 2 * Real.cos (2 * Real.pi * (i : ℝ) * α)) :=
    ⟨_, fun _ _ => rfl⟩
  have hGc : ∀ T, Continuous (G T) := by
    intro T
    have e : G T = fun α => ∏ i ∈ T, (2 + 2 * Real.cos (2 * Real.pi * (i : ℝ) * α)) :=
      funext (hG T)
    rw [e]
    exact continuous_finsetProd _ (fun i _ => by fun_prop)
  have hG0 : ∀ α, G ∅ α = 1 := by
    intro α
    rw [hG, Finset.prod_empty]
  have hGins : ∀ i T, i ∉ T → ∀ α, G (insert i T) α = (2 + 2 * cs i α) * G T α := by
    intro i T hi α
    rw [hG, hG, hcs, Finset.prod_insert hi]
  -- nonnegativity of the cosine coefficients
  have hP : ∀ T : Finset ℕ, ∀ m : ℕ, 0 ≤ ∫ α in (0:ℝ)..1, G T α * cs m α := by
    intro T
    induction T using Finset.induction_on with
    | empty =>
      intro m
      have e : (∫ α in (0:ℝ)..1, G ∅ α * cs m α) = ∫ α in (0:ℝ)..1, cs m α := by
        simp only [hG0, one_mul]
      rw [e]
      rcases Nat.eq_zero_or_pos m with h0 | h0
      · subst h0
        simp only [hcs0]
        simp
      · exact (hK m h0).ge
    | insert i T hi ih =>
      intro m
      obtain ⟨d, hd⟩ : ∃ d : ℕ, ∀ α, 2 * cs i α * cs m α = cs (m + i) α + cs d α := by
        rcases le_total i m with him | him
        · exact ⟨m - i, fun α => hprod1 i m α him⟩
        · exact ⟨i - m, fun α => hprod2 i m α him⟩
      have e1 : (∫ α in (0:ℝ)..1, G (insert i T) α * cs m α)
          = ∫ α in (0:ℝ)..1, (2 * (G T α * cs m α) + 1 * (G T α * cs (m + i) α)
              + 1 * (G T α * cs d α) + 0 * G T α + 0) := by
        refine intervalIntegral.integral_congr (fun α _ => ?_)
        show G (insert i T) α * cs m α = 2 * (G T α * cs m α) + 1 * (G T α * cs (m + i) α)
              + 1 * (G T α * cs d α) + 0 * G T α + 0
        rw [hGins i T hi α]
        linear_combination (G T α) * hd α
      have e2 : (∫ α in (0:ℝ)..1, (2 * (G T α * cs m α) + 1 * (G T α * cs (m + i) α)
              + 1 * (G T α * cs d α) + 0 * G T α + 0))
          = 2 * (∫ α in (0:ℝ)..1, G T α * cs m α) + 1 * (∫ α in (0:ℝ)..1, G T α * cs (m + i) α)
              + 1 * (∫ α in (0:ℝ)..1, G T α * cs d α) + 0 * (∫ α in (0:ℝ)..1, G T α) + 0 :=
        key (fun α => G T α * cs m α) (fun α => G T α * cs (m + i) α)
          (fun α => G T α * cs d α) (fun α => G T α)
          ((hGc T).mul (hcsc m)) ((hGc T).mul (hcsc (m + i))) ((hGc T).mul (hcsc d)) (hGc T)
          2 1 1 0 0
      rw [e1, e2]
      nlinarith [ih m, ih (m + i), ih d]
  -- the set S is nonempty
  have hN4 : (4:ℝ) ≤ N := by exact_mod_cast le_trans (le_max_right 2 4) hN
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hl4 : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4:ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
    norm_num
  have hlN : 2 * Real.log 2 ≤ Real.log N := by
    rw [← hl4]
    exact Real.log_le_log (by norm_num) hN4
  have hq : 2 ≤ Real.log N / Real.log 2 := by
    rw [le_div_iff₀ hl2]
    exact hlN
  have hδ2 : δ < 1 / 2 := lt_of_lt_of_le hδ (min_le_right _ _)
  have h1 : 1 ≤ S.card := by
    rw [hcard]
    apply Nat.le_floor
    simp only [Nat.cast_one]
    nlinarith
  obtain ⟨j, hj⟩ := Finset.card_pos.1 h1
  have hj0 : 0 < j := (hS j hj).1
  -- the constant c
  have hCpos : 0 < C := by linarith
  have hpos : 0 < C * 2 ^ S.card := mul_pos hCpos (pow_pos two_pos _)
  obtain ⟨c, hcdef⟩ : ∃ c : ℝ, c = Real.sqrt (C * 2 ^ S.card) := ⟨_, rfl⟩
  rw [← hcdef] at hI1
  have hc : 0 < c := by
    rw [hcdef]
    exact Real.sqrt_pos.2 hpos
  have hcsq : c ^ 2 = C * 2 ^ S.card := by
    rw [hcdef]
    exact Real.sq_sqrt hpos.le
  -- the Fourier product
  have hFc : Continuous (fun α => OMA.S_mo_261255.fourierProduct S α) := by
    simp only [OMA.S_mo_261255.fourierProduct]
    exact continuous_finsetProd _ (fun i _ => by fun_prop)
  have hF2 : ∀ α, OMA.S_mo_261255.fourierProduct S α ^ 2 = G S α := by
    intro α
    rw [hG]
    simp only [OMA.S_mo_261255.fourierProduct]
    rw [← Finset.prod_pow]
    refine Finset.prod_congr rfl (fun i _ => ?_)
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp only [Complex.add_re, Complex.one_re, Complex.add_im, Complex.one_im,
      Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
    linear_combination Real.sin_sq_add_cos_sq (2 * Real.pi * (i : ℝ) * α)
  have hGS : ∀ α, G S α = (2 + 2 * cs j α) * G (S.erase j) α := by
    intro α
    have e := hGins j (S.erase j) (Finset.notMem_erase j S) α
    rwa [Finset.insert_erase hj] at e
  have hdbl : ∀ α, 2 * cs j α * cs j α = cs (j + j) α + 1 := by
    intro α
    have e := hprod1 j j α le_rfl
    rwa [Nat.sub_self, hcs0] at e
  have hF2c : Continuous (fun α => OMA.S_mo_261255.fourierProduct S α ^ 2) := hFc.pow 2
  -- lower bound for the cosine coefficient
  have eA : (∫ α in (0:ℝ)..1, (1 * (OMA.S_mo_261255.fourierProduct S α ^ 2 * cs j α)
        + (-1 / 2) * OMA.S_mo_261255.fourierProduct S α ^ 2
        + 0 * OMA.S_mo_261255.fourierProduct S α + 0 * OMA.S_mo_261255.fourierProduct S α + 0))
      = 1 * (∫ α in (0:ℝ)..1, OMA.S_mo_261255.fourierProduct S α ^ 2 * cs j α)
        + (-1 / 2) * (∫ α in (0:ℝ)..1, OMA.S_mo_261255.fourierProduct S α ^ 2)
        + 0 * (∫ α in (0:ℝ)..1, OMA.S_mo_261255.fourierProduct S α)
        + 0 * (∫ α in (0:ℝ)..1, OMA.S_mo_261255.fourierProduct S α) + 0 :=
    key (fun α => OMA.S_mo_261255.fourierProduct S α ^ 2 * cs j α)
      (fun α => OMA.S_mo_261255.fourierProduct S α ^ 2)
      (fun α => OMA.S_mo_261255.fourierProduct S α) (fun α => OMA.S_mo_261255.fourierProduct S α)
      (hF2c.mul (hcsc j)) hF2c hFc hFc 1 (-1 / 2) 0 0 0
  have eB : (∫ α in (0:ℝ)..1, (1 * (OMA.S_mo_261255.fourierProduct S α ^ 2 * cs j α)
        + (-1 / 2) * OMA.S_mo_261255.fourierProduct S α ^ 2
        + 0 * OMA.S_mo_261255.fourierProduct S α + 0 * OMA.S_mo_261255.fourierProduct S α + 0))
      = ∫ α in (0:ℝ)..1, (1 * (G (S.erase j) α * cs j α) + 1 * (G (S.erase j) α * cs (j + j) α)
        + 0 * G (S.erase j) α + 0 * G (S.erase j) α + 0) := by
    refine intervalIntegral.integral_congr (fun α _ => ?_)
    show 1 * (OMA.S_mo_261255.fourierProduct S α ^ 2 * cs j α)
        + (-1 / 2) * OMA.S_mo_261255.fourierProduct S α ^ 2
        + 0 * OMA.S_mo_261255.fourierProduct S α + 0 * OMA.S_mo_261255.fourierProduct S α + 0
      = 1 * (G (S.erase j) α * cs j α) + 1 * (G (S.erase j) α * cs (j + j) α)
        + 0 * G (S.erase j) α + 0 * G (S.erase j) α + 0
    rw [hF2 α, hGS α]
    linear_combination (G (S.erase j) α) * hdbl α
  have eC : (∫ α in (0:ℝ)..1, (1 * (G (S.erase j) α * cs j α)
        + 1 * (G (S.erase j) α * cs (j + j) α)
        + 0 * G (S.erase j) α + 0 * G (S.erase j) α + 0))
      = 1 * (∫ α in (0:ℝ)..1, G (S.erase j) α * cs j α)
        + 1 * (∫ α in (0:ℝ)..1, G (S.erase j) α * cs (j + j) α)
        + 0 * (∫ α in (0:ℝ)..1, G (S.erase j) α)
        + 0 * (∫ α in (0:ℝ)..1, G (S.erase j) α) + 0 :=
    key (fun α => G (S.erase j) α * cs j α) (fun α => G (S.erase j) α * cs (j + j) α)
      (fun α => G (S.erase j) α) (fun α => G (S.erase j) α)
      ((hGc _).mul (hcsc j)) ((hGc _).mul (hcsc (j + j))) (hGc _) (hGc _) 1 1 0 0 0
  have hA := hP (S.erase j) j
  have hB := hP (S.erase j) (j + j)
  have hJ : (1 / 2) * (∫ α in (0:ℝ)..1, OMA.S_mo_261255.fourierProduct S α ^ 2)
      ≤ ∫ α in (0:ℝ)..1, OMA.S_mo_261255.fourierProduct S α ^ 2 * cs j α := by
    rw [eB, eC] at eA
    linarith
  -- upper bound from the pointwise inequality
  have hD : 0 ≤ ∫ α in (0:ℝ)..1, (33 / 8 * OMA.S_mo_261255.fourierProduct S α ^ 2
      + (-8 * c) * OMA.S_mo_261255.fourierProduct S α
      + (-1) * (OMA.S_mo_261255.fourierProduct S α ^ 2 * cs j α)
      + c ^ 2 * cs j α + 33 / 8 * c ^ 2) := by
    refine intervalIntegral.integral_nonneg zero_le_one (fun α _ => ?_)
    obtain ⟨hu0, hu1⟩ := hbd j α
    obtain ⟨x, hx⟩ : ∃ x : ℝ, x = OMA.S_mo_261255.fourierProduct S α := ⟨_, rfl⟩
    obtain ⟨u, hu⟩ : ∃ u : ℝ, u = cs j α := ⟨_, rfl⟩
    rw [← hu] at hu0 hu1
    show 0 ≤ 33 / 8 * OMA.S_mo_261255.fourierProduct S α ^ 2
      + (-8 * c) * OMA.S_mo_261255.fourierProduct S α
      + (-1) * (OMA.S_mo_261255.fourierProduct S α ^ 2 * cs j α)
      + c ^ 2 * cs j α + 33 / 8 * c ^ 2
    rw [← hx, ← hu]
    rcases le_total (c ^ 2) (x ^ 2) with hxc | hxc
    · have hm := mul_le_mul_of_nonneg_left hu1 (sub_nonneg.2 hxc)
      nlinarith [sq_nonneg (25 * x - 32 * c), sq_nonneg c]
    · have hu0' : -u ≤ 1 := by linarith
      have hm := mul_le_mul_of_nonneg_left hu0' (sub_nonneg.2 hxc)
      nlinarith [sq_nonneg (32 * x - 25 * c), sq_nonneg x]
  have eD : (∫ α in (0:ℝ)..1, (33 / 8 * OMA.S_mo_261255.fourierProduct S α ^ 2
      + (-8 * c) * OMA.S_mo_261255.fourierProduct S α
      + (-1) * (OMA.S_mo_261255.fourierProduct S α ^ 2 * cs j α)
      + c ^ 2 * cs j α + 33 / 8 * c ^ 2))
      = 33 / 8 * (∫ α in (0:ℝ)..1, OMA.S_mo_261255.fourierProduct S α ^ 2)
        + (-8 * c) * (∫ α in (0:ℝ)..1, OMA.S_mo_261255.fourierProduct S α)
        + (-1) * (∫ α in (0:ℝ)..1, OMA.S_mo_261255.fourierProduct S α ^ 2 * cs j α)
        + c ^ 2 * (∫ α in (0:ℝ)..1, cs j α) + 33 / 8 * c ^ 2 :=
    key (fun α => OMA.S_mo_261255.fourierProduct S α ^ 2)
      (fun α => OMA.S_mo_261255.fourierProduct S α)
      (fun α => OMA.S_mo_261255.fourierProduct S α ^ 2 * cs j α) (fun α => cs j α)
      hF2c hFc (hF2c.mul (hcsc j)) (hcsc j) (33 / 8) (-8 * c) (-1) (c ^ 2) (33 / 8 * c ^ 2)
  rw [eD, hK j hj0] at hD
  rw [← hcsq] at hI2
  have hm := mul_le_mul_of_nonneg_left hI1 hc.le
  have hc2 : 0 < c ^ 2 := pow_pos hc 2
  nlinarith
