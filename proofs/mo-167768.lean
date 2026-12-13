import OMAStatements.S_mo_167768
import Mathlib

/-!
Cauchy–Schwarz bounds the collision sum from below and each probability
is at most one. Jensen for the logarithm compares the entropies.
-/

open OMA.S_mo_167768 in
theorem OMA.solution : type_of% @OMA.S_mo_167768.main := by
  intro n hn
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  constructor
  · intro p hp hs
    unfold renyi2 shannon
    have hc := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun _ : Fin n => (1 : ℝ)) p
    simp only [one_mul, hs, one_pow, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, mul_one] at hc
    have hl : (n : ℝ)⁻¹ ≤ ∑ i, p i ^ 2 := by
      rw [inv_le_iff_one_le_mul₀' hn']
      exact hc
    refine ⟨neg_nonneg.mpr (Real.log_nonpos ((inv_pos.mpr hn').le.trans hl) ?_), ?_, ?_⟩
    · calc
        _ ≤ ∑ i, p i := by
          apply Finset.sum_le_sum
          intro i _
          have hi : p i ≤ 1 := (Finset.single_le_sum (f := p)
            (fun j _ => (hp j).le) (Finset.mem_univ i)).trans_eq hs
          nlinarith [hp i]
        _ = 1 := hs
    · have h := Real.log_le_log (inv_pos.mpr hn') hl
      rw [Real.log_inv] at h
      linarith
    · apply neg_le_neg
      simpa only [smul_eq_mul, sq] using
        strictConcaveOn_log_Ioi.concaveOn.le_map_sum (p := p)
          (fun i _ => (hp i).le) hs (fun i _ => hp i)
  · unfold renyi2
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      one_div, sq, ← mul_assoc, mul_inv_cancel₀ hn'.ne', one_mul, Real.log_inv, neg_neg]
