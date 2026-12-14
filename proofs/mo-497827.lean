import OMAStatements.S_mo_497827
import Mathlib

/-!
Apply Minkowski to the rows raised to the smaller exponent.
Transposition gives the other inequality. The diagonal reduces to powers of two.
-/

open OMA.S_mo_497827 in
theorem OMA.solution : type_of% @OMA.S_mo_497827.main := by
  have H {m n : ℕ} (p q : ℝ) (f : Fin m → Fin n → ℝ)
      (hp : 0 < p) (hq : 0 < q) (hle : q ≤ p) (hf : ∀ j x, 0 ≤ f j x) :
      tlNorm p q f ≤ besovNorm p q f := by
    have hr : 1 ≤ p / q := (one_le_div hq).2 hle
    have hr' : 0 < p / q := by positivity
    have hn (j x) : 0 ≤ f j x ^ q := Real.rpow_nonneg (hf j x) _
    have hs (s : Finset (Fin m)) (x) : 0 ≤ ∑ j ∈ s, f j x ^ q :=
      Finset.sum_nonneg fun j _ => hn j x
    have hpow (j x) : (f j x ^ q) ^ (p / q) = f j x ^ p := by
      rw [← Real.rpow_mul (hf j x), show q * (p / q) = p by field_simp]
    have aux (s : Finset (Fin m)) :
        (∑ x, (∑ j ∈ s, f j x ^ q) ^ (p / q)) ^ (1 / (p / q)) ≤
          ∑ j ∈ s, (∑ x, f j x ^ p) ^ (q / p) := by
      induction s using Finset.induction_on with
      | empty => simp only [Finset.sum_empty, Finset.sum_const_zero, Real.zero_rpow hr'.ne', Real.zero_rpow (by positivity : 1 / (p / q) ≠ 0), le_refl]
      | @insert j s hj ih =>
        simp only [Finset.sum_insert hj]
        refine (Real.Lp_add_le_of_nonneg Finset.univ (f := fun x => f j x ^ q)
          (g := fun x => ∑ i ∈ s, f i x ^ q) hr (fun x _ => hn j x) (fun x _ => hs s x)).trans ?_
        refine add_le_add ?_ ih
        simp only [hpow, one_div, inv_div, le_refl]
    unfold tlNorm besovNorm
    have hsum : 0 ≤ ∑ x, (∑ j, f j x ^ q) ^ (p / q) :=
      Finset.sum_nonneg fun x _ => Real.rpow_nonneg (hs Finset.univ x) _
    have h := Real.rpow_le_rpow (Real.rpow_nonneg hsum _) (aux Finset.univ) (by positivity : 0 ≤ 1 / q)
    rw [← Real.rpow_mul hsum,
      show 1 / (p / q) * (1 / q) = 1 / p by field_simp] at h
    exact h
  refine ⟨@H, ?_, ?_, ?_⟩
  · intro m n p f hp hf
    exact le_antisymm (H p p f hp hp le_rfl hf)
      (H p p (fun x j => f j x) hp hp le_rfl (fun x j => hf j x))
  · intro m n p q f hp hq hle hf
    exact H q p (fun x j => f j x) hq hp hle (fun x j => hf j x)
  · intro p q hp hq diag
    have hd (a b : ℝ) (hb : 0 < b) :
        tlNorm a b diag = (2 : ℝ) ^ (1 / a) := by
      norm_num [tlNorm, diag, Fin.sum_univ_two, Real.zero_rpow hb.ne']
    have h₁ := hd p q hq
    have h₂ : besovNorm p q diag = (2 : ℝ) ^ (1 / q) := by
      norm_num [besovNorm, diag, Fin.sum_univ_two, Real.zero_rpow hp.ne']
    rw [h₁, h₂]
    exact ⟨rfl, rfl, fun h => Real.rpow_lt_rpow_of_exponent_lt (by norm_num)
      (one_div_lt_one_div_of_lt hq h), fun h => Real.rpow_lt_rpow_of_exponent_lt
      (by norm_num) (one_div_lt_one_div_of_lt hp h)⟩
