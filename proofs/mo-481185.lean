import OMAStatements.S_mo_481185
import Mathlib

/-!
All five parts are checked directly.
1. The Hodge star swaps three pairs of coordinates; everything reduces to the identity
   `|F|^2 - <F, *F> = (F0 - F3)^2 + (F1 - F4)^2 + (F2 - F5)^2`. The second variation uses
   that `t <F(t), *F(t)>` is constant, and a slope argument at `0` (only continuity of `F'`).
2. The radial integral has the explicit primitive `-(l^4 (3 r^2 + l^2)) / (12 (l^2 + r^2)^3)`.
3. The derivatives of the 't Hooft potential are computed coordinatewise.
4. Linear independence: approach `p a` along a coordinate axis; after multiplying by `t^3`
   (resp. `t^2`) all other terms stay continuous, which forces `beta a nu = 0`, then
   `alpha a = 0`.
5. Arithmetic by `omega`.
-/

open OMA.S_mo_481185 in
theorem OMA.solution : type_of% @OMA.S_mo_481185.main := by
  have e0 : ∀ G : Fin 6 → ℝ, hodgeStar4 G 0 = G 3 := fun _ => rfl
  have e1 : ∀ G : Fin 6 → ℝ, hodgeStar4 G 1 = G 4 := fun _ => rfl
  have e2 : ∀ G : Fin 6 → ℝ, hodgeStar4 G 2 = G 5 := fun _ => rfl
  have e3 : ∀ G : Fin 6 → ℝ, hodgeStar4 G 3 = G 0 := fun _ => rfl
  have e4 : ∀ G : Fin 6 → ℝ, hodgeStar4 G 4 = G 1 := fun _ => rfl
  have e5 : ∀ G : Fin 6 → ℝ, hodgeStar4 G 5 = G 2 := fun _ => rfl
  obtain ⟨σ, hσ⟩ : ∃ σ : Fin 6 → Fin 6, ∀ (G : Fin 6 → ℝ) (i : Fin 6),
      hodgeStar4 G i = G (σ i) :=
    ⟨![3, 4, 5, 0, 1, 2], fun G i => by fin_cases i <;> rfl⟩
  have hsq : ∀ G : Fin 6 → ℝ, formNormSq (asdPart G) =
      ((G 0 - G 3) ^ 2 + (G 1 - G 4) ^ 2 + (G 2 - G 5) ^ 2) / 2 := by
    intro G
    simp only [formNormSq, asdPart, Fin.sum_univ_six, e0, e1, e2, e3, e4, e5]
    ring
  have hA : ∀ F : Fin 6 → ℝ, formNormSq F - formInner F (hodgeStar4 F) =
      (F 0 - F 3) ^ 2 + (F 1 - F 4) ^ 2 + (F 2 - F 5) ^ 2 := by
    intro F
    simp only [formNormSq, formInner, Fin.sum_univ_six, e0, e1, e2, e3, e4, e5]
    ring
  have hiff : ∀ G : Fin 6 → ℝ,
      (G 0 - G 3) ^ 2 + (G 1 - G 4) ^ 2 + (G 2 - G 5) ^ 2 = 0 ↔ hodgeStar4 G = G := by
    intro G
    constructor
    · intro h
      have s0 : (G 0 - G 3) ^ 2 = 0 := by
        linarith [sq_nonneg (G 0 - G 3), sq_nonneg (G 1 - G 4), sq_nonneg (G 2 - G 5)]
      have s1 : (G 1 - G 4) ^ 2 = 0 := by
        linarith [sq_nonneg (G 0 - G 3), sq_nonneg (G 1 - G 4), sq_nonneg (G 2 - G 5)]
      have s2 : (G 2 - G 5) ^ 2 = 0 := by
        linarith [sq_nonneg (G 0 - G 3), sq_nonneg (G 1 - G 4), sq_nonneg (G 2 - G 5)]
      have a0 : G 0 = G 3 := sub_eq_zero.1 ((pow_eq_zero_iff two_ne_zero).1 s0)
      have a1 : G 1 = G 4 := sub_eq_zero.1 ((pow_eq_zero_iff two_ne_zero).1 s1)
      have a2 : G 2 = G 5 := sub_eq_zero.1 ((pow_eq_zero_iff two_ne_zero).1 s2)
      funext i
      fin_cases i
      exacts [a0.symm, a1.symm, a2.symm, a0, a1, a2]
    · intro h
      have a0 : G 3 = G 0 := congrFun h 0
      have a1 : G 4 = G 1 := congrFun h 1
      have a2 : G 5 = G 2 := congrFun h 2
      rw [a0, a1, a2]
      ring
  have hpow2 : ∀ (f : ℝ → ℝ) (f' y : ℝ), HasDerivAt f f' y →
      HasDerivAt (fun s => f s ^ 2) (2 * f y * f') y :=
    fun f f' y h => (h.fun_pow 2).congr_deriv (by norm_num)
  have hpow3 : ∀ (f : ℝ → ℝ) (f' y : ℝ), HasDerivAt f f' y →
      HasDerivAt (fun s => f s ^ 3) (3 * f y ^ 2 * f') y :=
    fun f f' y h => (h.fun_pow 3).congr_deriv (by norm_num)
  refine ⟨⟨?_, ?_⟩, ?_, ?_, ?_, ?_⟩
  -- Part 1a
  · intro F
    refine ⟨?_, ?_, ?_⟩
    · funext i
      fin_cases i <;> rfl
    · rw [hA, hsq]
      ring
    · rw [← hiff, ← hA]
      constructor <;> intro h <;> linarith
  -- Part 1b
  · intro F F' Q hF hc hQ h0
    have hz : ∀ t, F t 0 * F' t 3 + F' t 0 * F t 3 + (F t 1 * F' t 4 + F' t 1 * F t 4) +
        (F t 2 * F' t 5 + F' t 2 * F t 5) = 0 := by
      intro t
      have h1 : HasDerivAt (fun s => formInner (F s) (hodgeStar4 (F s))) 0 t := by
        have e : (fun s => formInner (F s) (hodgeStar4 (F s))) = fun _ => Q := funext hQ
        rw [e]
        exact hasDerivAt_const t Q
      have e : (fun s => formInner (F s) (hodgeStar4 (F s))) =
          fun s => 2 * (F s 0 * F s 3 + F s 1 * F s 4 + F s 2 * F s 5) := by
        funext s
        simp only [formInner, Fin.sum_univ_six, e0, e1, e2, e3, e4, e5]
        ring
      have h2 : HasDerivAt (fun s => formInner (F s) (hodgeStar4 (F s)))
          (2 * (F t 0 * F' t 3 + F' t 0 * F t 3 + (F t 1 * F' t 4 + F' t 1 * F t 4) +
            (F t 2 * F' t 5 + F' t 2 * F t 5))) t := by
        rw [e]
        exact ((((hF t 0).fun_mul (hF t 3)).fun_add ((hF t 1).fun_mul (hF t 4))).fun_add
          ((hF t 2).fun_mul (hF t 5))).const_mul 2 |>.congr_deriv (by ring)
      have u := h1.unique h2
      linear_combination (-1 / 2 : ℝ) * u
    have hB1 : ∀ t, HasDerivAt (fun s => formNormSq (F s))
        (4 * formInner (asdPart (F t)) (asdPart (F' t))) t := by
      intro t
      have e : (fun s => formNormSq (F s)) = fun s => F s 0 * F s 0 + F s 1 * F s 1 +
          F s 2 * F s 2 + F s 3 * F s 3 + F s 4 * F s 4 + F s 5 * F s 5 := by
        funext s
        simp only [formNormSq, Fin.sum_univ_six, sq]
      rw [e]
      refine ((((((hF t 0).fun_mul (hF t 0)).fun_add ((hF t 1).fun_mul (hF t 1))).fun_add
        ((hF t 2).fun_mul (hF t 2))).fun_add ((hF t 3).fun_mul (hF t 3))).fun_add
        ((hF t 4).fun_mul (hF t 4))).fun_add ((hF t 5).fun_mul (hF t 5)) |>.congr_deriv ?_
      simp only [formInner, asdPart, Fin.sum_univ_six, e0, e1, e2, e3, e4, e5]
      linear_combination 2 * hz t
    have ha0 : asdPart (F 0) = 0 := by
      funext i
      simp [asdPart, h0]
    have key : ∀ (a b : ℝ → ℝ) (a' : ℝ), a 0 = 0 → HasDerivAt a a' 0 → ContinuousAt b 0 →
        HasDerivAt (fun t => a t * b t) (a' * b 0) 0 := by
      intro a b a' ha hd hb
      rw [hasDerivAt_iff_tendsto_slope] at hd ⊢
      have hb' : Filter.Tendsto b (nhdsWithin 0 {0}ᶜ) (nhds (b 0)) :=
        hb.tendsto.mono_left nhdsWithin_le_nhds
      refine (hd.mul hb').congr' ?_
      filter_upwards with t
      simp only [slope_def_field, ha]
      ring
    refine ⟨hB1, (hB1 0).congr_deriv (by simp [formInner, ha0]), ?_, ?_⟩
    · have hi : ∀ i ∈ (Finset.univ : Finset (Fin 6)),
          HasDerivAt (fun t => asdPart (F t) i * asdPart (F' t) i)
            (asdPart (F' 0) i * asdPart (F' 0) i) 0 := by
        intro i _
        apply key
        · simp [asdPart, h0]
        · have := ((hF 0 i).fun_sub (hF 0 (σ i))).div_const 2
          simp only [asdPart, hσ]
          exact this
        · simp only [asdPart, hσ]
          exact ((hc i).sub (hc (σ i))).div_const 2
      exact ((HasDerivAt.fun_sum hi).const_mul 4).congr_deriv (by simp only [formNormSq, sq])
    · rw [hsq, ← hiff]
      constructor <;> intro h <;> linarith
  -- Part 2
  · intro lam hlam
    have hV : ∀ r : ℝ, HasDerivAt (fun r => lam ^ 2 + r ^ 2) (2 * r) r := fun r =>
      ((hasDerivAt_const r (lam ^ 2)).fun_add (hpow2 _ _ r (hasDerivAt_id' r))).congr_deriv
        (by ring)
    have hdr : ∀ r : ℝ, HasDerivAt
        (fun r => -(lam ^ 4 * (3 * r ^ 2 + lam ^ 2)) / (12 * (lam ^ 2 + r ^ 2) ^ 3))
        (lam ^ 4 * r ^ 3 / (lam ^ 2 + r ^ 2) ^ 4) r := by
      intro r
      have hN : HasDerivAt (fun r => -(lam ^ 4 * (3 * r ^ 2 + lam ^ 2)))
          (-(lam ^ 4 * (3 * (2 * r * 1) + 0))) r :=
        (((((hpow2 _ _ r (hasDerivAt_id' r)).const_mul 3).fun_add
          (hasDerivAt_const r (lam ^ 2))).const_mul (lam ^ 4))).fun_neg
      have hD : HasDerivAt (fun r => 12 * (lam ^ 2 + r ^ 2) ^ 3)
          (12 * (3 * (lam ^ 2 + r ^ 2) ^ 2 * (2 * r))) r :=
        (hpow3 _ _ r (hV r)).const_mul 12
      refine (hN.fun_div hD (by positivity)).congr_deriv ?_
      rw [div_eq_div_iff (by positivity) (by positivity)]
      ring
    have hC : ∀ R : ℝ, 0 ≤ R →
        (∫ r in (0 : ℝ)..R, lam ^ 4 * r ^ 3 / (lam ^ 2 + r ^ 2) ^ 4) =
          1 / 12 - lam ^ 4 * (3 * R ^ 2 + lam ^ 2) / (12 * (lam ^ 2 + R ^ 2) ^ 3) := by
      intro R _
      have hint : IntervalIntegrable (fun r : ℝ => lam ^ 4 * r ^ 3 / (lam ^ 2 + r ^ 2) ^ 4)
          MeasureTheory.volume 0 R :=
        ((by fun_prop : Continuous fun r : ℝ => lam ^ 4 * r ^ 3).div
          (by fun_prop : Continuous fun r : ℝ => (lam ^ 2 + r ^ 2) ^ 4)
          (fun r => by positivity)).intervalIntegrable 0 R
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun r _ => hdr r) hint]
      have hz0 : -(lam ^ 4 * (3 * 0 ^ 2 + lam ^ 2)) / (12 * (lam ^ 2 + 0 ^ 2) ^ 3) =
          -(1 / 12) := by
        rw [div_eq_iff (by positivity)]
        ring
      rw [hz0]
      ring
    refine ⟨hC, ?_⟩
    have hg : Filter.Tendsto
        (fun R : ℝ => lam ^ 4 * (3 * R ^ 2 + lam ^ 2) / (12 * (lam ^ 2 + R ^ 2) ^ 3))
        Filter.atTop (nhds 0) := by
      have hup : Filter.Tendsto (fun R : ℝ => lam ^ 2 / (4 * (lam ^ 2 + R ^ 2)))
          Filter.atTop (nhds 0) :=
        tendsto_const_nhds.div_atTop
          (Filter.tendsto_atTop_mono
            (fun R => by nlinarith [sq_nonneg lam, sq_nonneg R] :
              ∀ R : ℝ, R ^ 2 ≤ 4 * (lam ^ 2 + R ^ 2))
            (Filter.tendsto_pow_atTop two_ne_zero))
      have hle : ∀ R : ℝ, lam ^ 4 * (3 * R ^ 2 + lam ^ 2) / (12 * (lam ^ 2 + R ^ 2) ^ 3) ≤
          lam ^ 2 / (4 * (lam ^ 2 + R ^ 2)) := by
        intro R
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        have hp : 0 ≤ 4 * lam ^ 2 * (lam ^ 2 + R ^ 2) *
            (2 * lam ^ 4 + 3 * lam ^ 2 * R ^ 2 + 3 * R ^ 4) := by positivity
        nlinarith [hp]
      exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hup
        (fun R => (by positivity :
          (0 : ℝ) ≤ lam ^ 4 * (3 * R ^ 2 + lam ^ 2) / (12 * (lam ^ 2 + R ^ 2) ^ 3))) hle
    have hT := (tendsto_const_nhds : Filter.Tendsto (fun _ : ℝ => (1 / 12 : ℝ)) Filter.atTop
      (nhds (1 / 12))).sub hg
    rw [sub_zero] at hT
    refine hT.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop 0] with R hR
    exact (hC R hR).symm
  -- Part 3
  · intro k p lam x hx
    have hDpos : ∀ q : Fin 4 → ℝ, x ≠ q → distSq4 x q ≠ 0 := by
      intro q hq h
      apply hq
      funext ν
      have h0 := (Finset.sum_eq_zero_iff_of_nonneg (fun ν _ => sq_nonneg (x ν - q ν))).1 h ν
        (Finset.mem_univ ν)
      exact sub_eq_zero.1 ((pow_eq_zero_iff two_ne_zero).1 h0)
    have hD : ∀ (q : Fin 4 → ℝ) (μ : Fin 4),
        HasDerivAt (fun s => distSq4 (Function.update x μ s) q) (2 * (x μ - q μ)) (x μ) := by
      intro q μ
      have h : ∀ ν ∈ (Finset.univ : Finset (Fin 4)),
          HasDerivAt (fun s => (Function.update x μ s ν - q ν) ^ 2)
            (if ν = μ then 2 * (x μ - q μ) else 0) (x μ) := by
        intro ν _
        by_cases hν : ν = μ
        · subst hν
          rw [if_pos rfl]
          simp only [Function.update_self]
          exact (hpow2 _ _ _ ((hasDerivAt_id' _).fun_sub
            (hasDerivAt_const _ _))).congr_deriv (by ring)
        · rw [if_neg hν]
          simp only [Function.update_of_ne hν]
          exact hasDerivAt_const _ _
      exact (HasDerivAt.fun_sum h).congr_deriv (by simp)
    refine ⟨fun μ => ?_, fun μ => ?_, ?_⟩
    · refine ((hasDerivAt_const (x μ) (1 : ℝ)).fun_add (HasDerivAt.fun_sum
        (fun a _ => (hasDerivAt_const (x μ) (lam a ^ 2)).fun_div (hD (p a) μ)
          (by rw [Function.update_eq_self]; exact hDpos (p a) (hx a))))).congr_deriv ?_
      rw [zero_add]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Function.update_eq_self]
      ring
    · have term : ∀ a ∈ (Finset.univ : Finset (Fin k)), HasDerivAt
          (fun s => -(2 * lam a ^ 2 * (Function.update x μ s μ - p a μ) /
            distSq4 (Function.update x μ s) (p a) ^ 2))
          (2 * lam a ^ 2 * (4 * (x μ - p a μ) ^ 2 - distSq4 x (p a)) /
            distSq4 x (p a) ^ 3) (x μ) := by
        intro a _
        have hne := hDpos (p a) (hx a)
        have hn : HasDerivAt (fun s => 2 * lam a ^ 2 * (Function.update x μ s μ - p a μ))
            (2 * lam a ^ 2 * (1 - 0)) (x μ) := by
          simp only [Function.update_self]
          exact ((hasDerivAt_id' (x μ)).fun_sub (hasDerivAt_const (x μ) (p a μ))).const_mul
            (2 * lam a ^ 2)
        have hd2 := hpow2 _ _ _ (hD (p a) μ)
        refine (hn.fun_div hd2 (by rw [Function.update_eq_self]; exact pow_ne_zero 2 hne)
          |>.fun_neg).congr_deriv ?_
        simp only [Function.update_eq_self]
        have hu : distSq4 x (p a) * (distSq4 x (p a))⁻¹ = 1 := mul_inv_cancel₀ hne
        linear_combination (-2 * lam a ^ 2 * (distSq4 x (p a))⁻¹ ^ 2 *
          (distSq4 x (p a) * (distSq4 x (p a))⁻¹) +
          8 * lam a ^ 2 * (x μ - p a μ) ^ 2 * (distSq4 x (p a))⁻¹ ^ 3) * hu
      exact HasDerivAt.fun_sum term
    · rw [Finset.sum_comm]
      refine Finset.sum_eq_zero fun a _ => ?_
      simp only [Fin.sum_univ_four, distSq4]
      rw [← add_div, ← add_div, ← add_div, div_eq_zero_iff]
      left
      ring
  -- Part 4
  · intro k p lam hp hlam α β hsum
    obtain ⟨S, hS⟩ : ∃ S : Fin k → (Fin 4 → ℝ) → ℝ, ∀ b x, S b x =
        α b * tHooftScaleDef p lam b x + ∑ μ : Fin 4, β b μ * tHooftCenterDef p lam b μ x :=
      ⟨_, fun _ _ => rfl⟩
    have hsum' : ∀ x : Fin 4 → ℝ, (∀ b, x ≠ p b) → ∑ b, S b x = 0 := by
      intro x hx
      simp only [hS]
      rw [Finset.sum_add_distrib]
      exact hsum x hx
    have hDc : ∀ q : Fin 4 → ℝ, Continuous (fun x : Fin 4 → ℝ => distSq4 x q) := by
      intro q
      unfold distSq4
      fun_prop
    have hDne : ∀ y q : Fin 4 → ℝ, y ≠ q → distSq4 y q ≠ 0 := by
      intro y q hq h
      apply hq
      funext ν
      have h0 := (Finset.sum_eq_zero_iff_of_nonneg (fun ν _ => sq_nonneg (y ν - q ν))).1 h ν
        (Finset.mem_univ ν)
      exact sub_eq_zero.1 ((pow_eq_zero_iff two_ne_zero).1 h0)
    have hScont : ∀ b y, y ≠ p b → ContinuousAt (S b) y := by
      intro b y hy
      have hd := hDne y (p b) hy
      have h1 : ContinuousAt (fun x => distSq4 x (p b)) y := (hDc (p b)).continuousAt
      have e : S b = fun x => α b * (2 * lam b / distSq4 x (p b)) +
          ∑ μ : Fin 4, β b μ * (2 * lam b ^ 2 * (x μ - p b μ) / distSq4 x (p b) ^ 2) := by
        funext x
        simp only [hS, tHooftScaleDef, tHooftCenterDef]
      rw [e]
      exact (continuousAt_const.mul (continuousAt_const.div h1 hd)).add
        (tendsto_finsetSum _ fun μ _ => continuousAt_const.mul
          ((continuousAt_const.mul ((continuous_apply μ).continuousAt.sub continuousAt_const)).div
            (h1.pow 2) (pow_ne_zero 2 hd)))
    have hpath : ∀ (a : Fin k) (ν : Fin 4),
        Continuous (fun t : ℝ => p a + t • (Pi.single ν (1 : ℝ) : Fin 4 → ℝ)) := by
      intro a ν
      fun_prop
    have hcomp : ∀ (a : Fin k) (ν : Fin 4) (t : ℝ) (μ : Fin 4),
        (p a + t • (Pi.single ν (1 : ℝ) : Fin 4 → ℝ)) μ - p a μ =
          t * (Pi.single ν (1 : ℝ) : Fin 4 → ℝ) μ := by
      intro a ν t μ
      simp
    have hDa : ∀ (a : Fin k) (ν : Fin 4) (t : ℝ),
        distSq4 (p a + t • (Pi.single ν (1 : ℝ) : Fin 4 → ℝ)) (p a) = t ^ 2 := by
      intro a ν t
      unfold distSq4
      simp only [hcomp]
      rw [Fintype.sum_eq_single ν (fun μ hμ => by simp [Pi.single_eq_of_ne hμ])]
      simp
    have hev : ∀ (a : Fin k) (ν : Fin 4), ∀ᶠ t in nhdsWithin (0 : ℝ) {0}ᶜ,
        ∀ b, p a + t • (Pi.single ν (1 : ℝ) : Fin 4 → ℝ) ≠ p b := by
      intro a ν
      rw [Filter.eventually_all]
      intro b
      by_cases hb : b = a
      · subst hb
        filter_upwards [self_mem_nhdsWithin] with t ht
        intro h
        have h2 := congrFun h ν
        simp at h2
        exact ht h2
      · have hne : p a ≠ p b := fun h => hb (hp h).symm
        have hc0 : ContinuousAt (fun t : ℝ => p a + t • (Pi.single ν (1 : ℝ) : Fin 4 → ℝ)) 0 :=
          (hpath a ν).continuousAt
        have := hc0.eventually_ne
          (by simpa using hne : p a + (0 : ℝ) • (Pi.single ν (1 : ℝ) : Fin 4 → ℝ) ≠ p b)
        exact nhdsWithin_le_nhds this
    have hRc : ∀ (a : Fin k) (ν : Fin 4), ContinuousAt (fun t : ℝ =>
        ∑ b ∈ Finset.univ.erase a, S b (p a + t • (Pi.single ν (1 : ℝ) : Fin 4 → ℝ))) 0 := by
      intro a ν
      exact tendsto_finsetSum _ fun b hb =>
        (hScont b (p a) fun h => Finset.ne_of_mem_erase hb (hp h).symm).comp_of_eq
          (hpath a ν).continuousAt (by simp)
    have hlim : ∀ (c : ℝ) (r : ℝ → ℝ), ContinuousAt r 0 →
        (∀ᶠ t in nhdsWithin (0 : ℝ) {0}ᶜ, c + t * r t = 0) → c = 0 := by
      intro c r hr hev'
      have hg : ContinuousAt (fun t => c + t * r t) 0 :=
        continuousAt_const.add (continuousAt_id.mul hr)
      have h1 := hg.tendsto.mono_left (nhdsWithin_le_nhds (s := {0}ᶜ))
      have h2 : Filter.Tendsto (fun t => c + t * r t) (nhdsWithin (0 : ℝ) {0}ᶜ) (nhds 0) :=
        tendsto_const_nhds.congr' (hev'.mono fun t ht => ht.symm)
      have h3 := tendsto_nhds_unique h1 h2
      simpa using h3
    have hβ : ∀ a ν, β a ν = 0 := by
      intro a ν
      have hla := hlam a
      have hc : 2 * lam a ^ 2 * β a ν = 0 := by
        refine hlim _ (fun t => 2 * α a * lam a + t ^ 2 *
          ∑ b ∈ Finset.univ.erase a, S b (p a + t • (Pi.single ν (1 : ℝ) : Fin 4 → ℝ)))
          (continuousAt_const.add ((continuousAt_id.pow 2).mul (hRc a ν))) ?_
        filter_upwards [hev a ν, self_mem_nhdsWithin] with t ht ht0
        show 2 * lam a ^ 2 * β a ν + t * (2 * α a * lam a + t ^ 2 *
          ∑ b ∈ Finset.univ.erase a, S b (p a + t • (Pi.single ν (1 : ℝ) : Fin 4 → ℝ))) = 0
        have ht0' : t ≠ 0 := ht0
        have h1 := hsum' _ ht
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a)] at h1
        have hu : t * t⁻¹ = 1 := mul_inv_cancel₀ ht0'
        have hSa : t ^ 3 * S a (p a + t • (Pi.single ν (1 : ℝ) : Fin 4 → ℝ)) =
            2 * α a * lam a * t + 2 * lam a ^ 2 * β a ν := by
          rw [hS]
          simp only [tHooftScaleDef, tHooftCenterDef, hDa, hcomp]
          rw [Fintype.sum_eq_single ν (fun μ hμ => by simp [Pi.single_eq_of_ne hμ])]
          simp only [Pi.single_eq_same]
          linear_combination (2 * α a * lam a * t * (t * t⁻¹ + 1) +
            2 * lam a ^ 2 * β a ν * ((t * t⁻¹) ^ 3 + (t * t⁻¹) ^ 2 + t * t⁻¹ + 1)) * hu
        linear_combination t ^ 3 * h1 - hSa
      exact (mul_eq_zero.1 hc).resolve_left (by positivity)
    have hα : ∀ a, α a = 0 := by
      intro a
      have hla := hlam a
      have hc : 2 * α a * lam a = 0 := by
        refine hlim _ (fun t => t *
          ∑ b ∈ Finset.univ.erase a, S b (p a + t • (Pi.single 0 (1 : ℝ) : Fin 4 → ℝ)))
          (continuousAt_id.mul (hRc a 0)) ?_
        filter_upwards [hev a 0, self_mem_nhdsWithin] with t ht ht0
        show 2 * α a * lam a + t * (t *
          ∑ b ∈ Finset.univ.erase a, S b (p a + t • (Pi.single 0 (1 : ℝ) : Fin 4 → ℝ))) = 0
        have ht0' : t ≠ 0 := ht0
        have h1 := hsum' _ ht
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a)] at h1
        have hu : t * t⁻¹ = 1 := mul_inv_cancel₀ ht0'
        have hSa : t ^ 2 * S a (p a + t • (Pi.single 0 (1 : ℝ) : Fin 4 → ℝ)) =
            2 * α a * lam a := by
          rw [hS]
          simp only [tHooftScaleDef, hDa, hβ, zero_mul, Finset.sum_const_zero, add_zero]
          linear_combination 2 * α a * lam a * (t * t⁻¹ + 1) * hu
        linear_combination t ^ 2 * h1 - hSa
      have h2 : 2 * α a = 0 := (mul_eq_zero.1 hc).resolve_right hla.ne'
      exact (mul_eq_zero.1 h2).resolve_left two_ne_zero
    exact ⟨hα, hβ⟩
  -- Part 5
  · exact ⟨fun k hk => by omega, fun k hk => by omega, fun k hk => by omega⟩
