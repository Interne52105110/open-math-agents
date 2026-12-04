import OMAStatements.S_arxiv_2111_01518
import Mathlib

/-!
Assume every coefficient of index at least 1 of `P + Q ∘ p` is rational. Let `T` be the
`ℚ`-span of `1` and of the coefficients `P.coeff n`, `n ≥ 2`; by linear independence
`P.coeff 1 ∉ T`. The coefficients of `Q ∘ p` of index at least 2 lie in `T`. Looking at the
coefficient of index `j * deg p`, a downward induction shows `Q.coeff j ∈ T` for all `j ≥ 1`
(the leading coefficient of `p ^ j` is a nonzero integer). Then the coefficient of index 1 of
`Q ∘ p` lies in `T`, hence so does `P.coeff 1`: contradiction.
-/

open Polynomial in
theorem OMA.solution : type_of% @OMA.S_arxiv_2111_01518.main := by
  intro P Q p hP hp hv
  by_contra hcon
  obtain ⟨v, hvdef, hvli⟩ : ∃ v : Fin (P.natDegree + 1) → ℝ,
      (∀ i, v i = if (i : ℕ) = 0 then (1 : ℝ) else P.coeff i) ∧ LinearIndependent ℚ v :=
    ⟨_, fun _ => rfl, hv⟩
  obtain ⟨i₁, hi₁⟩ : ∃ i : Fin (P.natDegree + 1), (i : ℕ) = 1 := ⟨⟨1, by omega⟩, rfl⟩
  set T : Submodule ℚ ℝ := Submodule.span ℚ (v '' {i | i ≠ i₁})
  have hrat : ∀ i, 1 ≤ i → ∃ r : ℚ,
      (r : ℝ) = P.coeff i + (Q.comp (p.map (Int.castRingHom ℝ))).coeff i := by
    intro i hi
    have h : ¬ Irrational ((P + Q.comp (p.map (Int.castRingHom ℝ))).coeff i) :=
      fun h' => hcon ⟨i, hi, h'⟩
    obtain ⟨r, hr⟩ : (P + Q.comp (p.map (Int.castRingHom ℝ))).coeff i ∈
        Set.range ((↑) : ℚ → ℝ) := not_not.mp h
    exact ⟨r, by rw [hr, coeff_add]⟩
  have hqmul : ∀ (r : ℚ) (t : ℝ), t ∈ T → (r : ℝ) * t ∈ T := by
    intro r t ht
    have := T.smul_mem r ht
    rwa [Rat.smul_def] at this
  have hzmul : ∀ (z : ℤ) (t : ℝ), t ∈ T → (z : ℝ) * t ∈ T := by
    intro z t ht
    have := hqmul z t ht
    rwa [Rat.cast_intCast] at this
  have hvmem : ∀ n (hn : n < P.natDegree + 1), n ≠ 1 → v ⟨n, hn⟩ ∈ T := by
    intro n hn hn1
    exact Submodule.subset_span (Set.mem_image_of_mem v
      (fun h => absurd ((congrArg Fin.val h).trans hi₁) hn1))
  have h1T : (1 : ℝ) ∈ T := by
    have := hvmem 0 (by omega) (by norm_num)
    rwa [hvdef, if_pos rfl] at this
  have hratT : ∀ r : ℚ, (r : ℝ) ∈ T := by
    intro r
    have := hqmul r 1 h1T
    rwa [mul_one] at this
  have hPT : ∀ n, 2 ≤ n → P.coeff n ∈ T := by
    intro n hn
    by_cases hnD : n ≤ P.natDegree
    · have := hvmem n (by omega) (by omega)
      rwa [hvdef, if_neg (show n ≠ 0 by omega)] at this
    · rw [coeff_eq_zero_of_natDegree_lt (by omega)]
      exact T.zero_mem
  have cT : ∀ n, 2 ≤ n → (Q.comp (p.map (Int.castRingHom ℝ))).coeff n ∈ T := by
    intro n hn
    obtain ⟨r, hr⟩ := hrat n (by omega)
    have : (Q.comp (p.map (Int.castRingHom ℝ))).coeff n = (r : ℝ) - P.coeff n := by
      rw [hr]; ring
    rw [this]
    exact T.sub_mem (hratT r) (hPT n hn)
  have hc : ∀ n, (Q.comp (p.map (Int.castRingHom ℝ))).coeff n =
      ∑ i ∈ Finset.range (Q.natDegree + 1), Q.coeff i * (((p ^ i).coeff n : ℤ) : ℝ) := by
    intro n
    rw [comp_eq_sum_left, sum_over_range _ (fun e => by simp), finsetSum_coeff]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [coeff_C_mul, ← Polynomial.map_pow, coeff_map, eq_intCast]
  have ha : p.coeff p.natDegree ≠ 0 := by
    have : p ≠ 0 := by
      rintro rfl
      simp at hp
    exact leadingCoeff_ne_zero.mpr this
  have hN0 : ∀ i n, i * p.natDegree < n → (p ^ i).coeff n = 0 :=
    fun i n h => coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt natDegree_pow_le h)
  have hNd : ∀ j, (p ^ j).coeff (j * p.natDegree) = p.coeff p.natDegree ^ j :=
    fun _ => coeff_pow_of_natDegree_le le_rfl
  have key : ∀ k j, 1 ≤ j → Q.natDegree < j + k → Q.coeff j ∈ T := by
    intro k
    induction k with
    | zero =>
      intro j _ hj
      rw [coeff_eq_zero_of_natDegree_lt (by omega)]
      exact T.zero_mem
    | succ k ih =>
      intro j hj1 hjk
      by_cases hjm : Q.natDegree < j
      · rw [coeff_eq_zero_of_natDegree_lt hjm]
        exact T.zero_mem
      have hjr : j ∈ Finset.range (Q.natDegree + 1) := Finset.mem_range.mpr (by omega)
      have hsum := hc (j * p.natDegree)
      rw [← Finset.add_sum_erase _ _ hjr, hNd j] at hsum
      have hrest : ∑ i ∈ (Finset.range (Q.natDegree + 1)).erase j,
          Q.coeff i * (((p ^ i).coeff (j * p.natDegree) : ℤ) : ℝ) ∈ T := by
        refine T.sum_mem (fun i hi => ?_)
        rcases lt_or_gt_of_ne (Finset.ne_of_mem_erase hi) with h | h
        · rw [hN0 i _ (by nlinarith), Int.cast_zero, mul_zero]
          exact T.zero_mem
        · rw [mul_comm]
          exact hzmul _ _ (ih i (by omega) (by omega))
      have hmain : Q.coeff j * ((p.coeff p.natDegree ^ j : ℤ) : ℝ) ∈ T := by
        have := T.sub_mem (cT (j * p.natDegree) (by nlinarith)) hrest
        rwa [hsum, add_sub_cancel_right] at this
      have hne : ((p.coeff p.natDegree ^ j : ℤ) : ℝ) ≠ 0 :=
        Int.cast_ne_zero.mpr (pow_ne_zero j ha)
      have := hqmul ((p.coeff p.natDegree ^ j : ℤ) : ℚ)⁻¹ _ hmain
      rwa [Rat.cast_inv, Rat.cast_intCast, mul_comm (Q.coeff j), ← mul_assoc,
        inv_mul_cancel₀ hne, one_mul] at this
  have hc1 : (Q.comp (p.map (Int.castRingHom ℝ))).coeff 1 ∈ T := by
    rw [hc 1]
    refine T.sum_mem (fun i _ => ?_)
    rcases Nat.eq_zero_or_pos i with h | h
    · rw [h, pow_zero, coeff_one, if_neg one_ne_zero, Int.cast_zero, mul_zero]
      exact T.zero_mem
    · rw [mul_comm]
      exact hzmul _ _ (key Q.natDegree i h (by omega))
  obtain ⟨r1, hr1⟩ := hrat 1 le_rfl
  have hP1 : P.coeff 1 ∈ T := by
    have : P.coeff 1 = (r1 : ℝ) - (Q.comp (p.map (Int.castRingHom ℝ))).coeff 1 := by
      rw [hr1]; ring
    rw [this]
    exact T.sub_mem (hratT r1) hc1
  have hvi : v i₁ = P.coeff 1 := by
    rw [hvdef, hi₁, if_neg one_ne_zero]
  exact hvli.notMem_span_image (s := {i | i ≠ i₁}) (x := i₁) (fun h => h rfl) (hvi ▸ hP1)
