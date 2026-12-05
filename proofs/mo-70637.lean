import OMAStatements.S_mo_70637
import Mathlib

/-!
The Hadamard rows are linear. If the midpoint property holds and d is a direction killed by the
active rows, then x plus or minus a small multiple of d stays in the slice, so d = 0. Conversely,
if y + z = 2 x with y, z in the slice, then y - x is killed by the active rows, hence y = x = z.
-/

open OMA.S_mo_70637 in
theorem OMA.solution : type_of% @OMA.S_mo_70637.main := by
  intro n a b _ _ x hx
  obtain ⟨hx0, hxs, hxc⟩ : x 0 = a ∧ (∑ i, x i) = b ∧ ∀ c, 0 ≤ hadamard n c x := hx
  have hlin : ∀ c (u v : G n → ℝ) (s : ℝ),
      hadamard n c (u + s • v) = hadamard n c u + s * hadamard n c v := by
    intro c u v s
    cases c with
    | inl i => simp only [hadamard, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    | inr k =>
      simp only [hadamard, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ => by ring
  constructor
  · intro hext d hd0 hds hdc
    have key : ∃ ε : ℝ, 0 < ε ∧ ∀ c, ε * |hadamard n c d| ≤ hadamard n c x := by
      let e : Row n → ℝ := fun c =>
        if hadamard n c x = 0 then 1 else hadamard n c x / (|hadamard n c d| + 1)
      have hpos : ∀ c, 0 < e c := by
        intro c
        simp only [e]
        split_ifs with h
        · exact one_pos
        · exact div_pos (lt_of_le_of_ne (hxc c) (Ne.symm h)) (by positivity)
      obtain ⟨ε, hε, hle⟩ : ∃ ε, 0 < ε ∧ ∀ c, ε ≤ e c :=
        ⟨Finset.univ.inf' ⟨Sum.inl 0, Finset.mem_univ _⟩ e,
          (Finset.lt_inf'_iff _).mpr fun c _ => hpos c,
          fun c => Finset.inf'_le _ (Finset.mem_univ c)⟩
      refine ⟨ε, hε, fun c => ?_⟩
      have hlec := hle c
      by_cases h : hadamard n c x = 0
      · rw [hdc c h, abs_zero, mul_zero]
        exact hxc c
      · have h1 : e c = hadamard n c x / (|hadamard n c d| + 1) := if_neg h
        rw [h1, le_div_iff₀ (by positivity)] at hlec
        exact le_trans (mul_le_mul_of_nonneg_left (by linarith) hε.le) hlec
    obtain ⟨ε, hε, hεc⟩ := key
    have hmem : ∀ s : ℝ, (s = ε ∨ s = -ε) → x + s • d ∈ slice n a b := by
      intro s hs
      show (x + s • d) 0 = a ∧ (∑ i, (x + s • d) i) = b ∧ ∀ c, 0 ≤ hadamard n c (x + s • d)
      refine ⟨?_, ?_, fun c => ?_⟩
      · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hd0, mul_zero, add_zero, hx0]
      · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, hds, hxs, mul_zero, add_zero]
      · rw [hlin]
        have h1 := neg_abs_le (hadamard n c d)
        have h2 := le_abs_self (hadamard n c d)
        have h3 := hεc c
        rcases hs with rfl | rfl <;> nlinarith
    have hyz : (x + ε • d) + (x + (-ε) • d) = x + x := by
      funext i
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      ring
    have heq := hext _ (hmem ε (Or.inl rfl)) _ (hmem (-ε) (Or.inr rfl)) hyz
    funext i
    have hi := congrFun heq i
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hi
    have h2 : ε * d i = 0 := by linarith
    exact (mul_eq_zero.mp h2).resolve_left hε.ne'
  · intro hd y hy z hz hyz
    obtain ⟨hy0, hys, hyc⟩ : y 0 = a ∧ (∑ i, y i) = b ∧ ∀ c, 0 ≤ hadamard n c y := hy
    obtain ⟨-, -, hzc⟩ : z 0 = a ∧ (∑ i, z i) = b ∧ ∀ c, 0 ≤ hadamard n c z := hz
    have hxy : x + (y - x) = y := by
      funext i
      simp only [Pi.add_apply, Pi.sub_apply]
      ring
    have hsub : ∀ c, hadamard n c (y - x) = hadamard n c y - hadamard n c x := by
      intro c
      have := hlin c x (y - x) 1
      rw [one_smul, one_mul, hxy] at this
      linarith
    have hdy := hd (y - x) (by simp only [Pi.sub_apply, hy0, hx0, sub_self])
      (by
        simp only [Pi.sub_apply]
        rw [Finset.sum_sub_distrib, hys, hxs, sub_self])
      (fun c hc => by
        have h1 := hlin c y z 1
        rw [one_smul, one_mul, hyz] at h1
        have h2 := hlin c x x 1
        rw [one_smul, one_mul, hc] at h2
        rw [hsub, hc]
        linarith [hyc c, hzc c])
    have hyx : y = x := sub_eq_zero.mp hdy
    rw [hyx] at hyz ⊢
    exact (add_left_cancel hyz).symm
