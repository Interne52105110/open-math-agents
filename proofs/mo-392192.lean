import OMAStatements.S_mo_392192
import Mathlib

/-!
Every `PolarField` is a genuine field (`Field.ofMinimalAxioms`), and its custom powers
`npow`/`zpow` are the usual `pow`/`zpow`. All character identities then follow from
`mul_zpow`, `zpow_add₀`, `zpow_mul` and `|a|^2 = a^2` (from `sgn a * |a| = a`,
`sgn a ^ 2 = 1`). The chart/frame bijection uses `χ(g_ij) χ(g_ji) = χ(1) = 1`, and the
Möbius computation uses `2 ≠ 0`.
-/

open OMA.S_mo_392192 in
theorem OMA.solution : type_of% @OMA.S_mo_392192.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro F Gr w w1 w2 A B
    let _ : Field F.K := @Field.ofMinimalAxioms F.K ⟨F.add⟩ ⟨F.mul⟩ ⟨F.neg⟩ ⟨F.inv⟩ ⟨F.zero⟩
      ⟨F.one⟩ F.add_assoc F.zero_add (fun a => (F.add_comm _ _).trans (F.add_neg a))
      F.mul_assoc F.mul_comm F.one_mul F.mul_inv F.inv_zero F.left_distrib
      ⟨F.one, F.zero, F.one_ne_zero⟩
    have hm : ∀ a b : F.K, F.mul a b = a * b := fun _ _ => rfl
    have hi : ∀ a : F.K, F.inv a = a⁻¹ := fun _ => rfl
    have hP : ∀ (x : F.K) (n : ℕ), npow F x n = x ^ n := by
      intro x n
      induction n with
      | zero => exact (pow_zero x).symm
      | succ k ih =>
        rw [show npow F x (k + 1) = F.mul (npow F x k) x from rfl, hm, ih, pow_succ]
    have hZ : ∀ (x : F.K) (w : ℤ), zpow F x w = x ^ w := by
      intro x w
      cases w with
      | ofNat k =>
        rw [show zpow F x (Int.ofNat k) = npow F x k from rfl, hP, Int.ofNat_eq_natCast,
          zpow_natCast]
      | negSucc k =>
        rw [show zpow F x (Int.negSucc k) = F.inv (npow F x (k + 1)) from rfl, hP, hi,
          zpow_negSucc]
    have habs : ∀ a b : F.K, F.abs (a * b) = F.abs a * F.abs b := F.abs_mul
    have hsgn : ∀ a b : F.K, F.sgn (a * b) = F.sgn a * F.sgn b := F.sgn_mul
    have hdet : ∀ a b : Gr.G, Gr.det (Gr.mul a b) = Gr.det a * Gr.det b := Gr.det_mul
    have hA := Gr.det_ne_zero A
    have hxA : F.abs (Gr.det A) ≠ 0 := F.abs_ne_zero _ hA
    have e1 : F.sgn (Gr.det A) * F.abs (Gr.det A) = Gr.det A := F.sgn_mul_abs _
    have e2 : F.sgn (Gr.det A) * F.sgn (Gr.det A) = 1 := F.sgn_sq _ hA
    have hsq : F.abs (Gr.det A) ^ (2 : ℤ) = Gr.det A ^ (2 : ℤ) := by
      rw [zpow_two, zpow_two]
      linear_combination (-(F.abs (Gr.det A) * F.abs (Gr.det A))) * e2 +
        (F.sgn (Gr.det A) * F.abs (Gr.det A) + Gr.det A) * e1
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp only [densityChar, hZ, hm, hdet, habs]
      exact mul_zpow _ _ _
    · exact (congrArg F.sgn (Gr.det_mul A B)).trans (F.sgn_mul _ _)
    · simp only [pseudoDensityChar, orientChar, densityChar, hZ, hm, hdet, habs, hsgn]
      rw [mul_zpow]
      ring
    · simp only [detChar, hZ, hm, hdet]
      exact mul_zpow _ _ _
    · simp only [densityChar, hZ, hm]
      exact zpow_add₀ hxA _ _
    · exact e2
    · simp only [pseudoDensityChar, orientChar, densityChar, hZ, hm, zpow_one]
      exact e1
    · simp only [densityChar, detChar, hZ]
      rw [zpow_mul, zpow_mul, hsq]
    · simp only [pseudoDensityChar, orientChar, densityChar, detChar, hZ, hm]
      rw [zpow_add₀ hxA, zpow_add₀ hA, zpow_mul, zpow_mul, hsq, zpow_one, zpow_one]
      linear_combination (Gr.det A ^ (2 : ℤ)) ^ w * e1
  · intro F Gr Atl χ
    let _ : Field F.K := @Field.ofMinimalAxioms F.K ⟨F.add⟩ ⟨F.mul⟩ ⟨F.neg⟩ ⟨F.inv⟩ ⟨F.zero⟩
      ⟨F.one⟩ F.add_assoc F.zero_add (fun a => (F.add_comm _ _).trans (F.add_neg a))
      F.mul_assoc F.mul_comm F.one_mul F.mul_inv F.inv_zero F.left_distrib
      ⟨F.one, F.zero, F.one_ne_zero⟩
    have hm : ∀ a b : F.K, F.mul a b = a * b := fun _ _ => rfl
    have hi : ∀ a : F.K, F.inv a = a⁻¹ := fun _ => rfl
    have h1 : F.one = 1 := rfl
    have hcm : ∀ a b, χ.chi (Gr.mul a b) = χ.chi a * χ.chi b := χ.chi_mul
    have hgji : ∀ i j, χ.chi (Atl.g i j) * χ.chi (Atl.g j i) = 1 := by
      intro i j
      rw [← hcm, Atl.g_cocycle, Atl.g_refl]
      exact χ.chi_one
    refine ⟨fun s hs => ⟨⟨?_, ?_⟩, ?_⟩, fun σ hσ => ?_⟩
    · intro i j A
      simp only [chartToFrame]
      rw [hs i j]
      simp only [hcm, hm, hi]
      rw [mul_inv, ← eq_inv_of_mul_eq_one_left (hgji i j)]
      ring
    · intro i A B
      simp only [chartToFrame, hcm, hm, hi]
      rw [mul_inv]
      ring
    · intro i
      simp only [frameToChart, chartToFrame, χ.chi_one, hm, hi, h1, inv_one, one_mul]
    · obtain ⟨h1σ, h2σ⟩ := hσ
      refine ⟨fun i j => ?_, fun i A => ?_⟩
      · show σ i Gr.one = F.mul (χ.chi (Atl.g i j)) (σ j Gr.one)
        rw [h1σ i j, Gr.mul_one, ← Gr.one_mul (Atl.g j i), h2σ j Gr.one (Atl.g j i)]
        simp only [hm, hi]
        rw [← eq_inv_of_mul_eq_one_left (hgji i j)]
      · show F.mul (F.inv (χ.chi A)) (σ i Gr.one) = σ i A
        rw [← h2σ, Gr.one_mul]
  · intro F Gr Atl h w i j
    show F.mul (orientChar Gr (Atl.g i j)) (densityChar Gr w (Atl.g i j)) = _
    rw [h i j, F.one_mul]
  · intro F
    let _ : Field F.K := @Field.ofMinimalAxioms F.K ⟨F.add⟩ ⟨F.mul⟩ ⟨F.neg⟩ ⟨F.inv⟩ ⟨F.zero⟩
      ⟨F.one⟩ F.add_assoc F.zero_add (fun a => (F.add_comm _ _).trans (F.add_neg a))
      F.mul_assoc F.mul_comm F.one_mul F.mul_inv F.inv_zero F.left_distrib
      ⟨F.one, F.zero, F.one_ne_zero⟩
    have hm : ∀ a b : F.K, F.mul a b = a * b := fun _ _ => rfl
    have hi : ∀ a : F.K, F.inv a = a⁻¹ := fun _ => rfl
    have hn : ∀ a : F.K, F.neg a = -a := fun _ => rfl
    have h1 : F.one = 1 := rfl
    have hP : ∀ (x : F.K) (n : ℕ), npow F x n = x ^ n := by
      intro x n
      induction n with
      | zero => exact (pow_zero x).symm
      | succ k ih =>
        rw [show npow F x (k + 1) = F.mul (npow F x k) x from rfl, hm, ih, pow_succ]
    have hZ : ∀ (x : F.K) (w : ℤ), zpow F x w = x ^ w := by
      intro x w
      cases w with
      | ofNat k =>
        rw [show zpow F x (Int.ofNat k) = npow F x k from rfl, hP, Int.ofNat_eq_natCast,
          zpow_natCast]
      | negSucc k =>
        rw [show zpow F x (Int.negSucc k) = F.inv (npow F x (k + 1)) from rfl, hP, hi,
          zpow_negSucc]
    refine ⟨fun s0 s1 e1 e2 => ?_, fun w => ⟨?_, ?_, F.one_ne_zero⟩⟩
    · rw [F.sgn_one, F.one_mul] at e1
      rw [F.sgn_neg_one] at e2
      simp only [hm, hn, h1] at e2
      have h2 : (1 + 1 : F.K) ≠ 0 := F.two_ne_zero
      have hs : (1 + 1 : F.K) * s1 = 0 := by linear_combination e2 - e1
      have hs1 : s1 = 0 := (mul_eq_zero.mp hs).resolve_left h2
      exact ⟨e1.trans hs1, hs1⟩
    · rw [F.abs_one, hZ, hm, h1, one_zpow, one_mul]
    · rw [F.abs_neg_one, hZ, hm, h1, one_zpow, one_mul]
