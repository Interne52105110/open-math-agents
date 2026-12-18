import OMAStatements.S_mo_287850
import Mathlib

/-!
The map `defect a` multiplies the coordinate `0` by `a` and fixes the other coordinates. So it is
injective when `a` is not a zero divisor, and its range is `{y | a ∣ y 0}`.
Over `ℤ_[p]` take `a = p`: injective, and `Pi.single 0 1` is not reached since `p` is not a unit.
Over `C(OnePoint ℕ, ℚ_[p])` take `a n = p ^ n * p ^ n`, `a ∞ = 0`. Then `b n = p ^ n`, `b ∞ = 0`
is a uniform limit of truncations `a * c_N`, but `b = a * c` would force `‖p‖ ^ n * ‖c n‖ = 1`,
contradicting the boundedness of `c`.
-/

open Filter Topology OnePoint in
theorem OMA.solution : type_of% @OMA.S_mo_287850.main := by
  intro p _
  have key : ∀ (R : Type) [NormedCommRing R] (a : R) (x : ℕ → R),
      OMA.S_mo_287850.defect a x 0 = a * x 0 ∧
      ∀ i, i ≠ 0 → OMA.S_mo_287850.defect a x i = x i := by
    intro R _ a x
    refine ⟨?_, fun i hi => ?_⟩
    · show x 0 - x 0 • (Pi.single (0 : ℕ) (1 - a) : ℕ → R) 0 = a * x 0
      rw [Pi.single_eq_same, smul_eq_mul]
      ring
    · show x i - x 0 • (Pi.single (0 : ℕ) (1 - a) : ℕ → R) i = x i
      rw [Pi.single_eq_of_ne hi, smul_zero, sub_zero]
  have inj : ∀ (R : Type) [NormedCommRing R] (a : R), (∀ c d : R, a * c = a * d → c = d) →
      Function.Injective (OMA.S_mo_287850.defect a) := by
    intro R _ a ha x y hxy
    funext i
    rcases eq_or_ne i 0 with rfl | hi
    · apply ha
      rw [← (key R a x).1, ← (key R a y).1, hxy]
    · rw [← (key R a x).2 i hi, ← (key R a y).2 i hi, hxy]
  have hq : (p : ℚ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  have hpZ : (p : ℤ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  have hr1 : ‖(p : ℚ_[p])‖ < 1 := Padic.norm_p_lt_one
  have ht := tendsto_pow_atTop_nhds_zero_of_norm_lt_one hr1
  let A : C(OnePoint ℕ, ℚ_[p]) :=
    OnePoint.continuousMapMkNat (fun n => (p : ℚ_[p]) ^ n * (p : ℚ_[p]) ^ n) 0
      (by simpa using ht.mul ht)
  let B : C(OnePoint ℕ, ℚ_[p]) := OnePoint.continuousMapMkNat (fun n => (p : ℚ_[p]) ^ n) 0 ht
  have hA : ∀ n : ℕ, A (n : OnePoint ℕ) = (p : ℚ_[p]) ^ n * (p : ℚ_[p]) ^ n := fun n => rfl
  have hAi : A ∞ = 0 := rfl
  have hB : ∀ n : ℕ, B (n : OnePoint ℕ) = (p : ℚ_[p]) ^ n := fun n => rfl
  have hBi : B ∞ = 0 := rfl
  have hAinj : ∀ c d : C(OnePoint ℕ, ℚ_[p]), A * c = A * d → c = d := by
    intro c d h
    have hn : ∀ n : ℕ, c (n : OnePoint ℕ) = d (n : OnePoint ℕ) := by
      intro n
      have e := congrArg (fun f => f (n : OnePoint ℕ)) h
      simp only [ContinuousMap.mul_apply, hA] at e
      exact mul_left_cancel₀ (mul_ne_zero (pow_ne_zero n hq) (pow_ne_zero n hq)) e
    ext x
    induction x using OnePoint.rec with
    | infty =>
      have hc := (OnePoint.continuous_iff_from_nat c).mp c.continuous
      have hd := (OnePoint.continuous_iff_from_nat d).mp d.continuous
      simp only [hn] at hc
      exact tendsto_nhds_unique hc hd
    | coe n => exact hn n
  refine ⟨⟨A, inj _ A hAinj, fun hcl => ?_⟩,
    ⟨p, inj _ _ (fun c d h => mul_left_cancel₀ hpZ h), fun hs => ?_⟩⟩
  · let C : ℕ → C(OnePoint ℕ, ℚ_[p]) := fun N =>
      OnePoint.continuousMapMkNat
        (fun n => if n ≤ N then ((p : ℚ_[p]) ^ n)⁻¹ else 0) 0
        (tendsto_const_nhds.congr' (Filter.eventually_atTop.mpr ⟨N + 1, fun n hn =>
          (if_neg (show ¬ n ≤ N by omega)).symm⟩))
    have hmem : ∀ N, (Pi.single 0 (A * C N) : ℕ → C(OnePoint ℕ, ℚ_[p])) ∈
        Set.range (OMA.S_mo_287850.defect A) := by
      intro N
      refine ⟨Pi.single 0 (C N), ?_⟩
      funext i
      rcases eq_or_ne i 0 with rfl | hi
      · rw [(key _ A _).1, Pi.single_eq_same, Pi.single_eq_same]
      · rw [(key _ A _).2 i hi, Pi.single_eq_of_ne hi, Pi.single_eq_of_ne hi]
    have hconv : Tendsto (fun N => A * C N) atTop (𝓝 B) := by
      rw [Metric.tendsto_atTop]
      intro ε hε
      obtain ⟨M, hM⟩ := exists_pow_lt_of_lt_one hε hr1
      refine ⟨M, fun N hN => ?_⟩
      rw [dist_eq_norm, ContinuousMap.norm_lt_iff _ hε]
      intro x
      induction x using OnePoint.rec with
      | infty =>
        rw [ContinuousMap.sub_apply, ContinuousMap.mul_apply, hAi, hBi, zero_mul, sub_zero,
          norm_zero]
        exact hε
      | coe n =>
        rw [ContinuousMap.sub_apply, ContinuousMap.mul_apply, hA, hB]
        show ‖(p : ℚ_[p]) ^ n * (p : ℚ_[p]) ^ n *
          (if n ≤ N then ((p : ℚ_[p]) ^ n)⁻¹ else 0) - (p : ℚ_[p]) ^ n‖ < ε
        split_ifs with h
        · rw [mul_assoc, mul_inv_cancel₀ (pow_ne_zero n hq), mul_one, sub_self, norm_zero]
          exact hε
        · rw [mul_zero, zero_sub, norm_neg, norm_pow]
          calc ‖(p : ℚ_[p])‖ ^ n ≤ ‖(p : ℚ_[p])‖ ^ M :=
                pow_le_pow_of_le_one (norm_nonneg _) hr1.le (by omega)
            _ < ε := hM
    have hlim : Tendsto (fun N => (Pi.single 0 (A * C N) : ℕ → C(OnePoint ℕ, ℚ_[p])))
        atTop (𝓝 (Pi.single 0 B)) := by
      have hc : Continuous (fun y : C(OnePoint ℕ, ℚ_[p]) =>
          (Pi.single 0 y : ℕ → C(OnePoint ℕ, ℚ_[p]))) :=
        continuous_single (A := fun _ : ℕ => C(OnePoint ℕ, ℚ_[p])) 0
      exact (hc.tendsto B).comp hconv
    obtain ⟨x, hx⟩ := hcl.mem_of_tendsto hlim (Eventually.of_forall hmem)
    have h0 := (key _ A x).1
    rw [hx, Pi.single_eq_same] at h0
    generalize x 0 = c at h0
    have hK : (0 : ℝ) < ‖c‖ + 1 := by positivity
    obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (inv_pos.mpr hK) hr1
    have e := congrArg (fun f => f (n : OnePoint ℕ)) h0
    simp only [ContinuousMap.mul_apply, hA, hB] at e
    have e2 : (1 : ℚ_[p]) = (p : ℚ_[p]) ^ n * c n := by
      apply mul_left_cancel₀ (pow_ne_zero n hq)
      rw [mul_one, ← mul_assoc]
      exact e
    have e3 := congrArg norm e2
    rw [norm_one, norm_mul, norm_pow] at e3
    have hb := ContinuousMap.norm_coe_le_norm c n
    have hr0 : 0 ≤ ‖(p : ℚ_[p])‖ ^ n := by positivity
    have h5 := mul_le_mul_of_nonneg_left hb hr0
    have h4 := mul_lt_mul_of_pos_right hn hK
    rw [inv_mul_cancel₀ hK.ne'] at h4
    nlinarith
  · obtain ⟨x, hx⟩ := hs (Pi.single 0 1)
    have h0 := (key _ (p : ℤ_[p]) x).1
    rw [hx, Pi.single_eq_same] at h0
    exact PadicInt.p_nonunit (IsUnit.of_mul_eq_one _ h0.symm)
