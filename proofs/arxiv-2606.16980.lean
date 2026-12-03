import OMAStatements.S_arxiv_2606_16980
import Mathlib

/-!
Evaluate the identity at signed coordinate vectors of the two spheres. Changing the signs of the
two points separately isolates each of the four terms, so each of them vanishes for every time and
every pair of coordinates. At the time `s` the factors of the terms in `a`, `b` and `d` are
nonzero (they are `sin θ`, `-cos θ` and a power of a nonzero number), and at time `0` the factor
of `c` is `sin (r 0)`, which is positive.
-/

theorem OMA.solution : type_of% @OMA.S_arxiv_2606_16980.main := by
  intro n hn r θ α s hr₀ hθ₀ hα₀ hθs hrs hαs a b c d h
  have hsq : ∀ (i : Fin n) (ε : ℝ), ε ^ 2 = 1 →
      ∑ k : Fin n, (if k = i then ε else 0) ^ 2 = 1 := by
    intro i ε hε
    rw [Finset.sum_eq_single i]
    · rw [if_pos rfl, hε]
    · intro k _ hk
      rw [if_neg hk]
      norm_num
    · intro hi
      exact absurd (Finset.mem_univ i) hi
  have hA : ∀ (v : Fin n → ℝ) (i : Fin n) (ε : ℝ),
      ∑ k : Fin n, v k * (if k = i then ε else 0) = v i * ε := by
    intro v i ε
    rw [Finset.sum_eq_single i]
    · rw [if_pos rfl]
    · intro k _ hk
      rw [if_neg hk, mul_zero]
    · intro hi
      exact absurd (Finset.mem_univ i) hi
  have hD : ∀ (i j : Fin n) (ε δ : ℝ),
      ∑ k : Fin n, ∑ l : Fin n, d k l * (if k = i then ε else 0) * (if l = j then δ else 0) =
        d i j * ε * δ := by
    intro i j ε δ
    rw [Finset.sum_eq_single i]
    · rw [Finset.sum_eq_single j]
      · rw [if_pos rfl, if_pos rfl]
      · intro l _ hl
        rw [if_neg hl, mul_zero]
      · intro hj
        exact absurd (Finset.mem_univ j) hj
    · intro k _ hk
      apply Finset.sum_eq_zero
      intro l _
      rw [if_neg hk, mul_zero, zero_mul]
    · intro hi
      exact absurd (Finset.mem_univ i) hi
  have key : ∀ (t : ℝ) (i j : Fin n) (ε δ : ℝ), ε ^ 2 = 1 → δ ^ 2 = 1 →
      OMA.S_arxiv_2606_16980.normalY (r t) (θ t) (α t) * (a i * ε) +
        OMA.S_arxiv_2606_16980.normalZ (r t) (θ t) (α t) * (b j * δ) +
        c * OMA.S_arxiv_2606_16980.normalT (r t) (α t) +
        OMA.S_arxiv_2606_16980.mixedWeight n (r t) (θ t) * (d i j * ε * δ) = 0 := by
    intro t i j ε δ hε hδ
    have h1 : OMA.S_arxiv_2606_16980.normalY (r t) (θ t) (α t) *
          (∑ k : Fin n, a k * (if k = i then ε else 0)) +
        OMA.S_arxiv_2606_16980.normalZ (r t) (θ t) (α t) *
          (∑ l : Fin n, b l * (if l = j then δ else 0)) +
        c * OMA.S_arxiv_2606_16980.normalT (r t) (α t) +
        OMA.S_arxiv_2606_16980.mixedWeight n (r t) (θ t) *
          (∑ k : Fin n, ∑ l : Fin n,
            d k l * (if k = i then ε else 0) * (if l = j then δ else 0)) = 0 :=
      h t ⟨fun k => if k = i then ε else 0, hsq i ε hε⟩
        ⟨fun k => if k = j then δ else 0, hsq j δ hδ⟩
    rw [hA, hA, hD] at h1
    exact h1
  have split : ∀ (t : ℝ) (i j : Fin n),
      OMA.S_arxiv_2606_16980.normalY (r t) (θ t) (α t) * a i = 0 ∧
      OMA.S_arxiv_2606_16980.normalZ (r t) (θ t) (α t) * b j = 0 ∧
      c * OMA.S_arxiv_2606_16980.normalT (r t) (α t) = 0 ∧
      OMA.S_arxiv_2606_16980.mixedWeight n (r t) (θ t) * d i j = 0 := by
    intro t i j
    have k1 := key t i j 1 1 (by norm_num) (by norm_num)
    have k2 := key t i j (-1) 1 (by norm_num) (by norm_num)
    have k3 := key t i j 1 (-1) (by norm_num) (by norm_num)
    have k4 := key t i j (-1) (-1) (by norm_num) (by norm_num)
    refine ⟨by linarith, by linarith, by linarith, by linarith⟩
  have hsθ : 0 < Real.sin (θ s) :=
    Real.sin_pos_of_pos_of_lt_pi hθs.1 (by linarith [hθs.2, Real.pi_pos])
  have hcθ : 0 < Real.cos (θ s) :=
    Real.cos_pos_of_mem_Ioo
      ⟨by linarith [hθs.1, Real.pi_pos], by linarith [hθs.2, Real.pi_pos]⟩
  have hY : OMA.S_arxiv_2606_16980.normalY (r s) (θ s) (α s) = Real.sin (θ s) := by
    unfold OMA.S_arxiv_2606_16980.normalY
    rw [hrs, hαs, Real.cos_pi_div_two, Real.sin_zero, Real.cos_zero]
    ring
  have hZ : OMA.S_arxiv_2606_16980.normalZ (r s) (θ s) (α s) = -Real.cos (θ s) := by
    unfold OMA.S_arxiv_2606_16980.normalZ
    rw [hrs, hαs, Real.cos_pi_div_two, Real.sin_zero, Real.cos_zero]
    ring
  have hT : OMA.S_arxiv_2606_16980.normalT (r 0) (α 0) = Real.sin (r 0) := by
    unfold OMA.S_arxiv_2606_16980.normalT
    rw [hα₀, Real.sin_neg, Real.sin_pi_div_two]
    ring
  have hW : OMA.S_arxiv_2606_16980.mixedWeight n (r s) (θ s) ≠ 0 := by
    unfold OMA.S_arxiv_2606_16980.mixedWeight
    rw [hrs, Real.sin_pi_div_two]
    exact pow_ne_zero _
      (mul_ne_zero (mul_ne_zero (by norm_num) (inv_ne_zero hcθ.ne')) (inv_ne_zero hsθ.ne'))
  have i0 : Fin n := ⟨0, by omega⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · funext i
    have h1 := (split s i i).1
    rw [hY] at h1
    exact (mul_eq_zero.mp h1).resolve_left hsθ.ne'
  · funext j
    have h1 := (split s j j).2.1
    rw [hZ] at h1
    exact (mul_eq_zero.mp h1).resolve_left (neg_ne_zero.mpr hcθ.ne')
  · have h1 := (split 0 i0 i0).2.2.1
    rw [hT] at h1
    exact (mul_eq_zero.mp h1).resolve_right (Real.sin_pos_of_pos_of_lt_pi hr₀.1 hr₀.2).ne'
  · funext i j
    have h1 := (split s i j).2.2.2
    exact (mul_eq_zero.mp h1).resolve_left hW
