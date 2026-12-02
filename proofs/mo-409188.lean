import OMAStatements.S_mo_409188
import Mathlib

/-!
The group axioms, the dilation identities and left invariance are polynomial identities in
the coordinates, and smoothness follows from the polynomial formulas. For the triangle
inequality write the fourth power of the gauge as the squared modulus of the complex number
`(x ^ 2 + y ^ 2) + 4 z i`; for a product this number is the sum of the two factors' numbers and
a cross term of modulus at most twice the product of the gauges, so the square root of the
fourth power is at most the square of the sum of the gauges (Cygan's argument). For the
counterexample take `s = M + 1`, the site `a = (s, 0, 3 s ^ 2 / 2)` and the point
`g = (0, -4 s, 4 s ^ 2)`: the fourth powers of the four distances are `512 s ^ 4 < 613 s ^ 4`
at `g` and `29 s ^ 4 < 32 s ^ 4` at the half-dilate, and the site is at distance more than `s`.
-/

private lemma mo_409188_mink (a1 a2 b1 b2 c1 c2 : ℝ) :
    Real.sqrt ((a1 + b1 + c1) ^ 2 + (a2 + b2 + c2) ^ 2) ≤
      Real.sqrt (a1 ^ 2 + a2 ^ 2) + Real.sqrt (b1 ^ 2 + b2 ^ 2) +
        Real.sqrt (c1 ^ 2 + c2 ^ 2) := by
  have h : ‖(⟨a1, a2⟩ : ℂ) + ⟨b1, b2⟩ + ⟨c1, c2⟩‖ ≤
      ‖(⟨a1, a2⟩ : ℂ)‖ + ‖(⟨b1, b2⟩ : ℂ)‖ + ‖(⟨c1, c2⟩ : ℂ)‖ := norm_add₃_le
  have e : (⟨a1, a2⟩ : ℂ) + ⟨b1, b2⟩ + ⟨c1, c2⟩ = ⟨a1 + b1 + c1, a2 + b2 + c2⟩ := rfl
  rw [e, Complex.norm_eq_sqrt_sq_add_sq, Complex.norm_eq_sqrt_sq_add_sq,
    Complex.norm_eq_sqrt_sq_add_sq, Complex.norm_eq_sqrt_sq_add_sq] at h
  exact h

open OMA.S_mo_409188 in
private lemma mo_409188_kdist (a b : H) :
    Kdist a b = Real.sqrt (Real.sqrt (rho (hmul (hinv a) b))) := rfl

open OMA.S_mo_409188 in
private lemma mo_409188_rho_inv_mul (a b : H) :
    rho (hmul (hinv a) b) = ((b.1 - a.1) ^ 2 + (b.2.1 - a.2.1) ^ 2) ^ 2 +
      16 * (b.2.2 - a.2.2 + (a.2.1 * b.1 - a.1 * b.2.1) / 2) ^ 2 := by
  simp only [rho, hmul, hinv]
  ring

open OMA.S_mo_409188 in
private lemma mo_409188_tri (g h : H) :
    Real.sqrt (Real.sqrt (rho (hmul g h))) ≤
      Real.sqrt (Real.sqrt (rho g)) + Real.sqrt (Real.sqrt (rho h)) := by
  obtain ⟨x, y, z⟩ := g
  obtain ⟨X, Y, Z⟩ := h
  have hg : rho (x, y, z) = (x ^ 2 + y ^ 2) ^ 2 + (4 * z) ^ 2 := by
    simp only [rho]
    ring
  have hh : rho (X, Y, Z) = (X ^ 2 + Y ^ 2) ^ 2 + (4 * Z) ^ 2 := by
    simp only [rho]
    ring
  have hgh : rho (hmul (x, y, z) (X, Y, Z)) =
      (x ^ 2 + y ^ 2 + (X ^ 2 + Y ^ 2) + 2 * (x * X + y * Y)) ^ 2 +
        (4 * z + 4 * Z + 2 * (x * Y - y * X)) ^ 2 := by
    simp only [rho, hmul]
    ring
  have hm := mo_409188_mink (x ^ 2 + y ^ 2) (4 * z) (X ^ 2 + Y ^ 2) (4 * Z)
    (2 * (x * X + y * Y)) (2 * (x * Y - y * X))
  rw [← hgh, ← hg, ← hh] at hm
  obtain ⟨Ng, hNg⟩ : ∃ Ng : ℝ, Ng = Real.sqrt (Real.sqrt (rho (x, y, z))) := ⟨_, rfl⟩
  obtain ⟨Nh, hNh⟩ : ∃ Nh : ℝ, Nh = Real.sqrt (Real.sqrt (rho (X, Y, Z))) := ⟨_, rfl⟩
  have hNg0 : 0 ≤ Ng := by
    rw [hNg]
    exact Real.sqrt_nonneg _
  have hNh0 : 0 ≤ Nh := by
    rw [hNh]
    exact Real.sqrt_nonneg _
  have hNg2 : Ng ^ 2 = Real.sqrt (rho (x, y, z)) := by
    rw [hNg]
    exact Real.sq_sqrt (Real.sqrt_nonneg _)
  have hNh2 : Nh ^ 2 = Real.sqrt (rho (X, Y, Z)) := by
    rw [hNh]
    exact Real.sq_sqrt (Real.sqrt_nonneg _)
  have hug : x ^ 2 + y ^ 2 ≤ Real.sqrt (rho (x, y, z)) := by
    rw [hg]
    calc x ^ 2 + y ^ 2 = Real.sqrt ((x ^ 2 + y ^ 2) ^ 2) :=
          (Real.sqrt_sq (by positivity)).symm
      _ ≤ Real.sqrt ((x ^ 2 + y ^ 2) ^ 2 + (4 * z) ^ 2) :=
          Real.sqrt_le_sqrt (le_add_of_nonneg_right (sq_nonneg _))
  have huh : X ^ 2 + Y ^ 2 ≤ Real.sqrt (rho (X, Y, Z)) := by
    rw [hh]
    calc X ^ 2 + Y ^ 2 = Real.sqrt ((X ^ 2 + Y ^ 2) ^ 2) :=
          (Real.sqrt_sq (by positivity)).symm
      _ ≤ Real.sqrt ((X ^ 2 + Y ^ 2) ^ 2 + (4 * Z) ^ 2) :=
          Real.sqrt_le_sqrt (le_add_of_nonneg_right (sq_nonneg _))
  have hc : Real.sqrt ((2 * (x * X + y * Y)) ^ 2 + (2 * (x * Y - y * X)) ^ 2) ≤
      2 * (Ng * Nh) := by
    have e : (2 * (x * X + y * Y)) ^ 2 + (2 * (x * Y - y * X)) ^ 2 =
        4 * ((x ^ 2 + y ^ 2) * (X ^ 2 + Y ^ 2)) := by ring
    have hle : 4 * ((x ^ 2 + y ^ 2) * (X ^ 2 + Y ^ 2)) ≤ (2 * (Ng * Nh)) ^ 2 := by
      have e2 : (2 * (Ng * Nh)) ^ 2 = 4 * (Ng ^ 2 * Nh ^ 2) := by ring
      rw [e2, hNg2, hNh2]
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul hug huh (by positivity) (Real.sqrt_nonneg _)) (by norm_num)
    calc Real.sqrt ((2 * (x * X + y * Y)) ^ 2 + (2 * (x * Y - y * X)) ^ 2)
        = Real.sqrt (4 * ((x ^ 2 + y ^ 2) * (X ^ 2 + Y ^ 2))) := by rw [e]
      _ ≤ Real.sqrt ((2 * (Ng * Nh)) ^ 2) := Real.sqrt_le_sqrt hle
      _ = 2 * (Ng * Nh) := Real.sqrt_sq (mul_nonneg zero_le_two (mul_nonneg hNg0 hNh0))
  have hfin : Real.sqrt (rho (hmul (x, y, z) (X, Y, Z))) ≤ (Ng + Nh) ^ 2 := by
    have e3 : (Ng + Nh) ^ 2 = Ng ^ 2 + Nh ^ 2 + 2 * (Ng * Nh) := by ring
    rw [e3, hNg2, hNh2]
    linarith
  rw [← hNg, ← hNh]
  calc Real.sqrt (Real.sqrt (rho (hmul (x, y, z) (X, Y, Z))))
      ≤ Real.sqrt ((Ng + Nh) ^ 2) := Real.sqrt_le_sqrt hfin
    _ = Ng + Nh := Real.sqrt_sq (add_nonneg hNg0 hNh0)

open OMA.S_mo_409188 in
private lemma mo_409188_checks : ModelChecks := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro a b c
    refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> simp only [hmul] <;> ring
  · intro a
    refine ⟨Prod.ext ?_ (Prod.ext ?_ ?_), Prod.ext ?_ (Prod.ext ?_ ?_)⟩
    · show (0 : ℝ) + a.1 = a.1
      ring
    · show (0 : ℝ) + a.2.1 = a.2.1
      ring
    · show (0 : ℝ) + a.2.2 + ((0 : ℝ) * a.2.1 - (0 : ℝ) * a.1) / 2 = a.2.2
      ring
    · show a.1 + (0 : ℝ) = a.1
      ring
    · show a.2.1 + (0 : ℝ) = a.2.1
      ring
    · show a.2.2 + (0 : ℝ) + (a.1 * (0 : ℝ) - a.2.1 * (0 : ℝ)) / 2 = a.2.2
      ring
  · intro a
    refine ⟨Prod.ext ?_ (Prod.ext ?_ ?_), Prod.ext ?_ (Prod.ext ?_ ?_)⟩
    · show -a.1 + a.1 = 0
      ring
    · show -a.2.1 + a.2.1 = 0
      ring
    · show -a.2.2 + a.2.2 + (-a.1 * a.2.1 - -a.2.1 * a.1) / 2 = 0
      ring
    · show a.1 + -a.1 = 0
      ring
    · show a.2.1 + -a.2.1 = 0
      ring
    · show a.2.2 + -a.2.2 + (a.1 * -a.2.1 - a.2.1 * -a.1) / 2 = 0
      ring
  · show ContDiff ℝ ⊤ (fun p : H × H => ((p.1.1 + p.2.1, p.1.2.1 + p.2.2.1,
      p.1.2.2 + p.2.2.2 + (p.1.1 * p.2.2.1 - p.1.2.1 * p.2.1) / 2) : H))
    fun_prop
  · show ContDiff ℝ ⊤ (fun g : H => ((-g.1, -g.2.1, -g.2.2) : H))
    fun_prop
  · intro a b c
    show hmul c (hmul (hmul (hmul a b) (hinv a)) (hinv b)) =
      hmul (hmul (hmul (hmul a b) (hinv a)) (hinv b)) c
    refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> simp only [hmul, hinv] <;> ring
  · intro a b
    exact Real.sqrt_nonneg _
  · intro a b
    rw [mo_409188_kdist, Real.sqrt_eq_zero (Real.sqrt_nonneg _), Real.sqrt_eq_zero',
      mo_409188_rho_inv_mul]
    constructor
    · intro hE
      have hQ0 := sq_nonneg (b.2.2 - a.2.2 + (a.2.1 * b.1 - a.1 * b.2.1) / 2)
      have hP0 := sq_nonneg ((b.1 - a.1) ^ 2 + (b.2.1 - a.2.1) ^ 2)
      have hP : ((b.1 - a.1) ^ 2 + (b.2.1 - a.2.1) ^ 2) ^ 2 = 0 :=
        le_antisymm (by linarith) hP0
      have hQ : (b.2.2 - a.2.2 + (a.2.1 * b.1 - a.1 * b.2.1) / 2) ^ 2 = 0 :=
        le_antisymm (by linarith) hQ0
      have hs : (b.1 - a.1) ^ 2 + (b.2.1 - a.2.1) ^ 2 = 0 :=
        (pow_eq_zero_iff two_ne_zero).1 hP
      have h1 : b.1 - a.1 = 0 :=
        (pow_eq_zero_iff two_ne_zero).1
          (le_antisymm (by linarith [sq_nonneg (b.2.1 - a.2.1)]) (sq_nonneg _))
      have h2 : b.2.1 - a.2.1 = 0 :=
        (pow_eq_zero_iff two_ne_zero).1
          (le_antisymm (by linarith [sq_nonneg (b.1 - a.1)]) (sq_nonneg _))
      have h3 : b.2.2 - a.2.2 + (a.2.1 * b.1 - a.1 * b.2.1) / 2 = 0 :=
        (pow_eq_zero_iff two_ne_zero).1 hQ
      have e1 : a.1 = b.1 := by linarith
      have e2 : a.2.1 = b.2.1 := by linarith
      have e3 : a.2.2 = b.2.2 := by
        rw [e1, e2] at h3
        linarith [h3, show b.2.1 * b.1 - b.1 * b.2.1 = (0 : ℝ) by ring]
      exact Prod.ext e1 (Prod.ext e2 e3)
    · intro hab
      rw [hab]
      refine le_of_eq ?_
      ring
  · intro a b
    rw [mo_409188_kdist, mo_409188_kdist, mo_409188_rho_inv_mul, mo_409188_rho_inv_mul]
    congr 2
    ring
  · intro a b c
    have h := mo_409188_tri (hmul (hinv a) b) (hmul (hinv b) c)
    have e : rho (hmul (hmul (hinv a) b) (hmul (hinv b) c)) = rho (hmul (hinv a) c) := by
      simp only [rho, hmul, hinv]
      ring
    rw [e] at h
    exact h
  · intro a b c
    have e : rho (hmul (hinv (hmul a b)) (hmul a c)) = rho (hmul (hinv b) c) := by
      simp only [rho, hmul, hinv]
      ring
    rw [mo_409188_kdist, mo_409188_kdist, e]
  · simp only [Kdist, rho, hmul, hinv]
    fun_prop
  · show ContDiff ℝ ⊤ (fun p : ℝ × H =>
      ((p.1 * p.2.1, p.1 * p.2.2.1, p.1 ^ 2 * p.2.2.2) : H))
    fun_prop
  · intro t a b
    refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> simp only [dil, hmul] <;> ring
  · intro a
    refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> simp only [dil] <;> ring
  · intro s t a
    refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> simp only [dil] <;> ring
  · intro t ht a b
    have e : rho (hmul (hinv (dil t a)) (dil t b)) =
        (t ^ 2) ^ 2 * rho (hmul (hinv a) b) := by
      simp only [rho, hmul, hinv, dil]
      ring
    rw [mo_409188_kdist, mo_409188_kdist, e, Real.sqrt_mul (sq_nonneg (t ^ 2)),
      Real.sqrt_sq (sq_nonneg t), Real.sqrt_mul (sq_nonneg t), Real.sqrt_sq ht.le]

open OMA.S_mo_409188 in
theorem OMA.solution : type_of% @OMA.S_mo_409188.main := by
  refine ⟨mo_409188_checks, ?_⟩
  intro M hM
  have hs4 : 0 < (M + 1) ^ 4 := pow_pos (by linarith) 4
  refine ⟨(M + 1, 0, 3 * (M + 1) ^ 2 / 2), (0, -4 * (M + 1), 4 * (M + 1) ^ 2), ?_, ?_, ?_⟩
  · have e : rho (hmul (hinv 0) (M + 1, 0, 3 * (M + 1) ^ 2 / 2)) = 37 * (M + 1) ^ 4 := by
      simp only [rho, hmul, hinv, Prod.fst_zero, Prod.snd_zero]
      ring
    rw [mo_409188_kdist, e]
    refine (Real.lt_sqrt hM.le).2 ((Real.lt_sqrt (sq_nonneg M)).2 ?_)
    nlinarith [pow_pos hM 2, pow_pos hM 3, pow_pos hM 4]
  · have e0 : rho (hmul (hinv 0) (0, -4 * (M + 1), 4 * (M + 1) ^ 2)) =
        512 * (M + 1) ^ 4 := by
      simp only [rho, hmul, hinv, Prod.fst_zero, Prod.snd_zero]
      ring
    have e1 : rho (hmul (hinv (M + 1, 0, 3 * (M + 1) ^ 2 / 2))
        (0, -4 * (M + 1), 4 * (M + 1) ^ 2)) = 613 * (M + 1) ^ 4 := by
      simp only [rho, hmul, hinv]
      ring
    rw [mo_409188_kdist, mo_409188_kdist, e0, e1]
    exact Real.sqrt_lt_sqrt (Real.sqrt_nonneg _)
      (Real.sqrt_lt_sqrt (by positivity) (by linarith))
  · have e0 : rho (hmul (hinv 0) (dil (1 / 2) (0, -4 * (M + 1), 4 * (M + 1) ^ 2))) =
        32 * (M + 1) ^ 4 := by
      simp only [rho, hmul, hinv, dil, Prod.fst_zero, Prod.snd_zero]
      ring
    have e1 : rho (hmul (hinv (M + 1, 0, 3 * (M + 1) ^ 2 / 2))
        (dil (1 / 2) (0, -4 * (M + 1), 4 * (M + 1) ^ 2))) = 29 * (M + 1) ^ 4 := by
      simp only [rho, hmul, hinv, dil]
      ring
    rw [mo_409188_kdist, mo_409188_kdist, e0, e1]
    exact Real.sqrt_lt_sqrt (Real.sqrt_nonneg _)
      (Real.sqrt_lt_sqrt (by positivity) (by linarith))
