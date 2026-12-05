import OMAStatements.S_mo_125606
import Mathlib

/-!
Part 1a: if `a i < b i`, every entry in rows `≤ i` and columns `≥ i` vanishes, and by
pigeonhole every permutation sends some column `≥ i` to a row `≤ i`, so every Leibniz
term is zero. Part 1b: `choose = descFactorial / k!`, i.e. `B` is the falling-factorial
matrix times a diagonal matrix. Part 2: Laplace expansion along row 0; the minors are
the binomial matrices of the shifted data, and `V (a ∘ succ) ≠ 0` cancels.
-/

open OMA.S_mo_125606 in
theorem OMA.solution : type_of% @OMA.S_mo_125606.main := by
  refine ⟨fun n a b ha hb => ⟨?_, ?_⟩, ?_⟩
  · rintro ⟨i, hi⟩
    have hdet : (B a b).det = 0 := by
      rw [Matrix.det_apply]
      refine Finset.sum_eq_zero (fun σ _ => ?_)
      obtain ⟨c, hc, hσ⟩ : ∃ c, i ≤ c ∧ σ c ≤ i := by
        by_contra hcon
        have hall : ∀ c, i ≤ c → i < σ c := fun c hc => lt_of_not_ge (fun h => hcon ⟨c, hc, h⟩)
        have hcard := Finset.card_le_card_of_injOn σ (s := Finset.Ici i) (t := Finset.Ioi i)
          (fun c hc => by
            simp only [Finset.mem_coe, Finset.mem_Ici, Finset.mem_Ioi] at hc ⊢
            exact hall c hc) σ.injective.injOn
        rw [Fin.card_Ici, Fin.card_Ioi] at hcard
        have := i.isLt
        omega
      refine smul_eq_zero_of_right _ (Finset.prod_eq_zero (Finset.mem_univ c) ?_)
      simp only [B, Matrix.of_apply, Nat.cast_eq_zero]
      exact Nat.choose_eq_zero_of_lt
        (lt_of_le_of_lt (ha.monotone hσ) (lt_of_lt_of_le hi (hb.monotone hc)))
    unfold binomSchur
    rw [hdet, zero_div]
  · have hB : B a b = (Matrix.of fun i j => ((a i).descFactorial (b j) : ℚ)) *
        Matrix.diagonal (fun j => (((b j).factorial : ℚ))⁻¹) := by
      ext i j
      rw [Matrix.mul_diagonal]
      simp only [B, Matrix.of_apply, Nat.descFactorial_eq_factorial_mul_choose, Nat.cast_mul]
      have hf : ((b j).factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (b j))
      linear_combination (-(((a i).choose (b j) : ℕ) : ℚ)) * mul_inv_cancel₀ hf
    unfold binomSchur shifted
    rw [hB, Matrix.det_mul, Matrix.det_diagonal, Finset.prod_inv_distrib]
    ring
  · intro n a b ha _
    have hV : V (a ∘ Fin.succ) ≠ 0 := by
      unfold V
      exact Matrix.det_vandermonde_ne_zero_iff.mpr
        (fun x y h => Fin.succ_injective _ (ha.injective (Nat.cast_injective h)))
    have gen : ∀ (s D W : ℚ), s * D / W = V (a ∘ Fin.succ) / W * (s * (D / V (a ∘ Fin.succ))) :=
      fun s D W => by linear_combination (-(s * D / W)) * mul_inv_cancel₀ hV
    unfold binomSchur
    rw [Matrix.det_succ_row_zero, Finset.sum_div, Finset.mul_sum]
    exact Finset.sum_congr rfl (fun j _ => gen _ _ _)
