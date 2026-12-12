import OMAStatements.S_mo_441214
import Mathlib

/-!
Expanding `‖A - u vᵀ‖²_F = ‖A‖² - 2 Σ_j v_j (Aᵀu)_j + ‖u‖² ‖v‖²` (and the symmetric form)
reduces every identity to a per-coordinate one-variable quadratic identity, checked with
`linear_combination` using `s * s⁻¹ = 1`, after splitting on the sign of `(A v)_i` for the
nonnegative problem. Inequalities follow from the identities and nonnegativity.
-/

open OMA.S_mo_441214 in
theorem OMA.solution : type_of% @OMA.S_mo_441214.main := by
  have sqn_nonneg : ∀ {k : ℕ} (x : Fin k → ℝ), 0 ≤ sqNorm x :=
    fun x => Finset.sum_nonneg (fun i _ => sq_nonneg (x i))
  have sqn_zero : ∀ {k : ℕ} (x : Fin k → ℝ), sqNorm x = 0 → x = 0 := by
    intro k x h
    funext i
    have h2 := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => sq_nonneg (x i))).mp h i
      (Finset.mem_univ i)
    exact pow_eq_zero_iff two_ne_zero |>.mp h2
  have H0 : ∀ {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (u : Fin m → ℝ) (v : Fin n → ℝ),
      frobSq (A - rankOne u v) =
        frobSq A - 2 * ∑ i, ∑ j, A i j * u i * v j + sqNorm u * sqNorm v := by
    intro m n A u v
    unfold frobSq sqNorm rankOne
    have hij : ∀ i j, ((A - Matrix.of fun i j => u i * v j) i j) ^ 2 =
        A i j ^ 2 - 2 * (A i j * u i * v j) + u i ^ 2 * v j ^ 2 := fun i j => by
      simp only [Matrix.sub_apply, Matrix.of_apply]
      ring
    rw [Finset.sum_mul_sum]
    simp only [hij, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.mul_sum]
  have E1 : ∀ {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (u : Fin m → ℝ) (v : Fin n → ℝ),
      frobSq (A - rankOne u v) =
        frobSq A + ∑ j, (sqNorm u * v j ^ 2 - 2 * (v j * A.transpose.mulVec u j)) := by
    intro m n A u v
    have hvw : ∑ j, v j * A.transpose.mulVec u j = ∑ i, ∑ j, A i j * u i * v j := by
      have hw : ∀ j, A.transpose.mulVec u j = ∑ i, A i j * u i := fun j => rfl
      simp only [hw, Finset.mul_sum]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => by ring))
    rw [H0, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hvw]
    unfold sqNorm
    ring
  have E2 : ∀ {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (u : Fin m → ℝ) (v : Fin n → ℝ),
      frobSq (A - rankOne u v) =
        frobSq A + ∑ i, (sqNorm v * u i ^ 2 - 2 * (u i * A.mulVec v i)) := by
    intro m n A u v
    have huz : ∑ i, u i * A.mulVec v i = ∑ i, ∑ j, A i j * u i * v j := by
      have hz : ∀ i, A.mulVec v i = ∑ j, A i j * v j := fun i => rfl
      simp only [hz, Finset.mul_sum]
      exact Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => by ring))
    rw [H0, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum, huz]
    unfold sqNorm
    ring
  -- Part 1
  have P1a : ∀ {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (u : Fin m → ℝ) (v : Fin n → ℝ),
      sqNorm u ≠ 0 →
      frobSq (A - rankOne u v) =
        frobSq (A - rankOne u (optV A u)) + sqNorm u * sqNorm (v - optV A u) := by
    intro m n A u v hs
    have h : sqNorm u * (sqNorm u)⁻¹ = 1 := mul_inv_cancel₀ hs
    have key : ∀ j, sqNorm u * v j ^ 2 - 2 * (v j * A.transpose.mulVec u j) =
        (sqNorm u * optV A u j ^ 2 - 2 * (optV A u j * A.transpose.mulVec u j)) +
          sqNorm u * (v j - optV A u j) ^ 2 := by
      intro j
      simp only [optV]
      linear_combination (2 * v j * A.transpose.mulVec u j -
        2 * A.transpose.mulVec u j ^ 2 * (sqNorm u)⁻¹) * h
    rw [E1, E1, Finset.sum_congr rfl (fun j _ => key j), Finset.sum_add_distrib,
      ← Finset.mul_sum]
    simp only [sqNorm, Pi.sub_apply]
    ring
  have P1c : ∀ {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (u : Fin m → ℝ) (v : Fin n → ℝ),
      sqNorm u ≠ 0 →
      frobSq (A - rankOne u (optV A u)) ≤ frobSq (A - rankOne u v) := by
    intro m n A u v hs
    rw [P1a A u v hs]
    have := mul_nonneg (sqn_nonneg u) (sqn_nonneg (v - optV A u))
    linarith
  -- Part 2
  have P2e : ∀ {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (v : Fin n → ℝ) (u : Fin m → ℝ),
      sqNorm v ≠ 0 →
      frobSq (A - rankOne u v) =
        frobSq (A - rankOne (optU A v) v) + sqNorm v * sqNorm (u - optU A v) +
          ∑ i : Fin m, optMu A v i * u i := by
    intro m n A v u ht
    have h : sqNorm v * (sqNorm v)⁻¹ = 1 := mul_inv_cancel₀ ht
    have key : ∀ i, sqNorm v * u i ^ 2 - 2 * (u i * A.mulVec v i) =
        (sqNorm v * optU A v i ^ 2 - 2 * (optU A v i * A.mulVec v i)) +
          sqNorm v * (u i - optU A v i) ^ 2 + optMu A v i * u i := by
      intro i
      simp only [optU, optMu]
      rcases le_total (A.mulVec v i) 0 with hz | hz
      · rw [max_eq_right hz, max_eq_left (by linarith : (0 : ℝ) ≤ -A.mulVec v i)]
        ring
      · rw [max_eq_left hz, max_eq_right (by linarith : -A.mulVec v i ≤ 0)]
        linear_combination (2 * u i * A.mulVec v i -
          2 * A.mulVec v i ^ 2 * (sqNorm v)⁻¹) * h
    rw [E2, E2, Finset.sum_congr rfl (fun i _ => key i), Finset.sum_add_distrib,
      Finset.sum_add_distrib, ← Finset.mul_sum]
    simp only [sqNorm, Pi.sub_apply]
    ring
  have P2le : ∀ {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (v : Fin n → ℝ) (u : Fin m → ℝ),
      sqNorm v ≠ 0 → (∀ i, 0 ≤ u i) →
      frobSq (A - rankOne (optU A v) v) ≤ frobSq (A - rankOne u v) := by
    intro m n A v u ht hu
    rw [P2e A v u ht]
    have h1 := mul_nonneg (sqn_nonneg v) (sqn_nonneg (u - optU A v))
    have h2 : 0 ≤ ∑ i, optMu A v i * u i :=
      Finset.sum_nonneg (fun i _ => mul_nonneg (mul_nonneg zero_le_two (le_max_right _ _)) (hu i))
    linarith
  refine ⟨?_, ?_, ⟨?_, ?_⟩, ?_⟩
  · intro m n A u v hs
    refine ⟨P1a A u v hs, ?_, P1c A u v hs, ?_⟩
    · have h : sqNorm u * (sqNorm u)⁻¹ = 1 := mul_inv_cancel₀ hs
      have key2 : ∀ j, sqNorm u * optV A u j ^ 2 - 2 * (optV A u j * A.transpose.mulVec u j) =
          -(A.transpose.mulVec u j ^ 2 / sqNorm u) := by
        intro j
        simp only [optV]
        linear_combination (A.transpose.mulVec u j ^ 2 * (sqNorm u)⁻¹) * h
      rw [E1, Finset.sum_congr rfl (fun j _ => key2 j), Finset.sum_neg_distrib,
        ← Finset.sum_div]
      simp only [sqNorm]
      ring
    · constructor
      · intro heq
        rw [P1a A u v hs] at heq
        have h0 : sqNorm u * sqNorm (v - optV A u) = 0 := by linarith
        have h1 : sqNorm (v - optV A u) = 0 := (mul_eq_zero.mp h0).resolve_left hs
        exact sub_eq_zero.mp (sqn_zero _ h1)
      · intro hv
        rw [hv]
  · intro m n A v ht
    have htpos : 0 < sqNorm v := lt_of_le_of_ne (sqn_nonneg v) (Ne.symm ht)
    have h : sqNorm v * (sqNorm v)⁻¹ = 1 := mul_inv_cancel₀ ht
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro i
      simp only [optU, optMu]
      rcases le_total (A.mulVec v i) 0 with hz | hz
      · rw [max_eq_right hz, max_eq_left (by linarith : (0 : ℝ) ≤ -A.mulVec v i)]
        ring
      · rw [max_eq_left hz, max_eq_right (by linarith : -A.mulVec v i ≤ 0)]
        linear_combination (2 * A.mulVec v i) * h
    · intro i
      exact div_nonneg (le_max_right _ _) htpos.le
    · intro i
      exact mul_nonneg zero_le_two (le_max_right _ _)
    · refine Finset.sum_eq_zero (fun i _ => ?_)
      simp only [optU, optMu]
      rcases le_total (A.mulVec v i) 0 with hz | hz
      · rw [max_eq_right hz]
        ring
      · rw [max_eq_right (by linarith : -A.mulVec v i ≤ 0)]
        ring
    · intro u hu
      exact ⟨P2e A v u ht, P2le A v u ht hu⟩
    · intro u μ hk hu hμ hsum
      have hprod : ∀ i, μ i * u i = 0 := fun i =>
        (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => mul_nonneg (hμ i) (hu i))).mp hsum i
          (Finset.mem_univ i)
      have per : ∀ i, u i = optU A v i ∧ μ i = optMu A v i := by
        intro i
        have hki := hk i
        simp only [optU, optMu]
        rcases mul_eq_zero.mp (hprod i) with h0 | h0
        · rw [h0] at hki
          have hz : 0 ≤ A.mulVec v i := by
            have := mul_nonneg htpos.le (hu i)
            linarith
          rw [max_eq_left hz, max_eq_right (by linarith : -A.mulVec v i ≤ 0), h0]
          refine ⟨?_, by ring⟩
          rw [eq_div_iff ht]
          linarith
        · rw [h0] at hki
          have hz : A.mulVec v i ≤ 0 := by linarith [hμ i]
          rw [max_eq_right hz, max_eq_left (by linarith : (0 : ℝ) ≤ -A.mulVec v i), h0]
          exact ⟨by ring, by linarith⟩
      exact ⟨funext fun i => (per i).1, funext fun i => (per i).2⟩
  · intro m n A u v hu ht hs
    exact ⟨P1c A (optU A v) v hs, P2le A v u ht hu⟩
  · intro m n A u v c hc
    have hc' : c * c⁻¹ = 1 := mul_inv_cancel₀ hc.ne'
    have hsq : ∀ {k : ℕ} (x : Fin k → ℝ), sqNorm (c • x) = c ^ 2 * sqNorm x := by
      intro k x
      unfold sqNorm
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl (fun i _ => by simp only [Pi.smul_apply, smul_eq_mul]; ring)
    have hU : optU A (c • v) = c⁻¹ • optU A v := by
      funext i
      simp only [optU, Pi.smul_apply, smul_eq_mul, Matrix.mulVec_smul, hsq]
      have hm : max (c * A.mulVec v i) 0 = c * max (A.mulVec v i) 0 := by
        rw [mul_max_of_nonneg _ _ hc.le, mul_zero]
      rw [hm]
      linear_combination (max (A.mulVec v i) 0 * (sqNorm v)⁻¹ * c⁻¹) * hc'
    refine ⟨?_, ?_, hU, ?_⟩
    · ext i j
      show c * u i * (c⁻¹ * v j) = u i * v j
      linear_combination (u i * v j) * hc'
    · funext j
      simp only [optV, Pi.smul_apply, smul_eq_mul, Matrix.mulVec_smul, hsq]
      linear_combination (A.transpose.mulVec u j * (sqNorm u)⁻¹ * c⁻¹) * hc'
    · rw [hU]
      ext i j
      show c⁻¹ * optU A v i * (c * v j) = optU A v i * v j
      linear_combination (optU A v i * v j) * hc'
  · intro m n u₀ v₀ v hu₀ hs₀ ha
    set a := ∑ j : Fin n, v₀ j * v j with ha_def
    have ht : sqNorm v ≠ 0 := by
      intro h0
      have hv := sqn_zero v h0
      rw [hv] at ha_def
      simp at ha_def
      linarith
    have htpos : 0 < sqNorm v := lt_of_le_of_ne (sqn_nonneg v) (Ne.symm ht)
    have hk : 0 < a / sqNorm v := div_pos ha htpos
    set k := a / sqNorm v with hk_def
    have hAv : ∀ i, (rankOne u₀ v₀).mulVec v i = u₀ i * a := by
      intro i
      show ∑ j, u₀ i * v₀ j * v j = u₀ i * a
      rw [ha_def, Finset.mul_sum]
      exact Finset.sum_congr rfl (fun j _ => by ring)
    have hu1 : optU (rankOne u₀ v₀) v = k • u₀ := by
      funext i
      simp only [optU, hAv, Pi.smul_apply, smul_eq_mul]
      rw [max_eq_left (mul_nonneg (hu₀ i) ha.le), hk_def]
      ring
    have hS1 : sqNorm (k • u₀) = k ^ 2 * sqNorm u₀ := by
      unfold sqNorm
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl (fun i _ => by simp only [Pi.smul_apply, smul_eq_mul]; ring)
    have hw : ∀ j, (rankOne u₀ v₀).transpose.mulVec (k • u₀) j = v₀ j * k * sqNorm u₀ := by
      intro j
      show ∑ i, u₀ i * v₀ j * (k • u₀) i = v₀ j * k * sqNorm u₀
      unfold sqNorm
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl (fun i _ => by simp only [Pi.smul_apply, smul_eq_mul]; ring)
    have hkk : k * k⁻¹ = 1 := mul_inv_cancel₀ hk.ne'
    have hss : sqNorm u₀ * (sqNorm u₀)⁻¹ = 1 := mul_inv_cancel₀ hs₀
    have h1 : rankOne (optU (rankOne u₀ v₀) v)
        (optV (rankOne u₀ v₀) (optU (rankOne u₀ v₀) v)) = rankOne u₀ v₀ := by
      rw [hu1]
      ext i j
      show (k • u₀) i * ((rankOne u₀ v₀).transpose.mulVec (k • u₀) j / sqNorm (k • u₀)) =
        u₀ i * v₀ j
      rw [hw, hS1]
      simp only [Pi.smul_apply, smul_eq_mul]
      linear_combination (u₀ i * v₀ j * (k * k⁻¹ + 1) * (sqNorm u₀ * (sqNorm u₀)⁻¹)) * hkk +
        (u₀ i * v₀ j) * hss
    show rankOne (optU (rankOne u₀ v₀) v) (optV (rankOne u₀ v₀) (optU (rankOne u₀ v₀) v)) =
        rankOne u₀ v₀ ∧
      frobSq (rankOne u₀ v₀ - rankOne (optU (rankOne u₀ v₀) v)
        (optV (rankOne u₀ v₀) (optU (rankOne u₀ v₀) v))) = 0
    refine ⟨h1, ?_⟩
    rw [h1, sub_self]
    simp [frobSq]
