import OMAStatements.S_arxiv_2009_03553
import Mathlib

/-!
In a field of characteristic zero `Ring.choose a d = (d !)⁻¹ * ∏ j < d, (a - j)`, so the function is
`(d !)⁻¹ * ∏ j < d, ((j - a) / m ^ (k + 1))` with `a = -(k + 1) m / ell`. For `m > 0` the `j`-th factor
is `j * m⁻¹ ^ (k + 1) + (k + 1) / ell * m⁻¹ ^ k`, which tends to `(k + 1) / ell * 0 ^ k`; the limit of
the product is the `d`-th power of that number, and the three cases of the statement follow.
-/

open Filter Topology in
theorem OMA.solution : type_of% @OMA.S_arxiv_2009_03553.main := by
  intro k d ell hell
  have key : ∀ a : ℂ, Ring.choose a d =
      (d.factorial : ℂ)⁻¹ * ∏ j ∈ Finset.range d, (a - (j : ℂ)) := by
    intro a
    rw [Ring.choose_eq_smul, ← Polynomial.aeval_eq_smeval, Polynomial.aeval_def,
      Polynomial.eval₂_eq_eval_map, descPochhammer_map, descPochhammer_eval_eq_prod_range,
      smul_eq_mul]
  have hinv : Tendsto (fun m : ℝ => ((m : ℂ))⁻¹) atTop (𝓝 0) := by
    have h1 : Tendsto (fun m : ℝ => ((m⁻¹ : ℝ) : ℂ)) atTop (𝓝 ((0 : ℝ) : ℂ)) :=
      (Complex.continuous_ofReal.tendsto 0).comp tendsto_inv_atTop_zero
    simpa using h1
  have hfac : ∀ j : ℕ, Tendsto (fun m : ℝ =>
      ((j : ℂ) - (-((k + 1 : ℕ) : ℂ) * (m : ℂ) / ell)) / (m : ℂ) ^ (k + 1)) atTop
      (𝓝 ((j : ℂ) * 0 ^ (k + 1) + ((k + 1 : ℕ) : ℂ) / ell * 0 ^ k)) := by
    intro j
    have h2 : Tendsto (fun m : ℝ => (j : ℂ) * ((m : ℂ))⁻¹ ^ (k + 1) +
        ((k + 1 : ℕ) : ℂ) / ell * ((m : ℂ))⁻¹ ^ k) atTop
        (𝓝 ((j : ℂ) * 0 ^ (k + 1) + ((k + 1 : ℕ) : ℂ) / ell * 0 ^ k)) :=
      ((hinv.pow (k + 1)).const_mul _).add ((hinv.pow k).const_mul _)
    refine h2.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with m hm
    have hm' : (m : ℂ) ≠ 0 := by exact_mod_cast hm.ne'
    rw [inv_pow, inv_pow, pow_succ]
    field_simp
    ring
  have hfin := (tendsto_finsetProd (Finset.range d) (fun j _ => hfac j)).const_mul
    ((d.factorial : ℂ)⁻¹)
  have hval : (d.factorial : ℂ)⁻¹ * ∏ j ∈ Finset.range d,
      ((j : ℂ) * 0 ^ (k + 1) + ((k + 1 : ℕ) : ℂ) / ell * 0 ^ k) =
      (if k = 0 then (ell⁻¹) ^ d / (d.factorial : ℂ) else if d = 0 then 1 else 0) := by
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · have h0 : ∀ j ∈ Finset.range d,
          ((j : ℂ) * 0 ^ (0 + 1) + ((0 + 1 : ℕ) : ℂ) / ell * 0 ^ 0) = ell⁻¹ := fun j _ => by simp
      rw [Finset.prod_congr rfl h0, Finset.prod_const, Finset.card_range, if_pos rfl]
      ring
    · have hk0 : k ≠ 0 := hk.ne'
      rcases Nat.eq_zero_or_pos d with rfl | hd
      · simp [hk0]
      · have h0 : ∀ j ∈ Finset.range d,
            ((j : ℂ) * 0 ^ (k + 1) + ((k + 1 : ℕ) : ℂ) / ell * 0 ^ k) = 0 := fun j _ => by
          simp [hk0]
        rw [Finset.prod_congr rfl h0, Finset.prod_const, Finset.card_range, zero_pow hd.ne',
          mul_zero, if_neg hk0, if_neg hd.ne']
  rw [← hval]
  refine hfin.congr ?_
  intro m
  have hneg : ∏ j ∈ Finset.range d, ((j : ℂ) - (-((k + 1 : ℕ) : ℂ) * (m : ℂ) / ell)) =
      (-1) ^ d * ∏ j ∈ Finset.range d, ((-((k + 1 : ℕ) : ℂ) * (m : ℂ) / ell) - (j : ℂ)) := by
    have h3 : ∀ j ∈ Finset.range d, ((j : ℂ) - (-((k + 1 : ℕ) : ℂ) * (m : ℂ) / ell)) =
        (-1) * ((-((k + 1 : ℕ) : ℂ) * (m : ℂ) / ell) - (j : ℂ)) := fun j _ => by ring
    rw [Finset.prod_congr rfl h3, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range]
  rw [key, Finset.prod_div_distrib, Finset.prod_const, Finset.card_range, ← pow_mul, hneg]
  ring
