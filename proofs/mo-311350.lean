import OMAStatements.S_mo_311350
import Mathlib

/-!
Covering argument. A singular matrix `A` with entries in `[0,1]` has a kernel vector `w` with
`w k = 1` and `|w j| ≤ 1`, so column `k` equals `-∑_{j ≠ k} w j • (column j)`. Rounding the other
columns and the other entries of `w` to the grid `-1 + t/m` (`t ≤ 2m`) gives a center within
sup-distance `(2n+1)/m` of `A`. There are `n (2m+1)^(n²-1)` centers, and the neighborhood is covered
by the sup-balls of radius `ε + (2n+1)/m` around them, each of volume `(2 (ε + (2n+1)/m))^(n²)`.
-/

theorem OMA.solution : type_of% @OMA.S_mo_311350.main := by
  intro n m hm ε hε
  obtain _ | n := n
  · calc MeasureTheory.volume (OMA.S_mo_311350.neighborhood 0 ε)
          ≤ MeasureTheory.volume (∅ : Set (Fin 0 → Fin 0 → ℝ)) := by
          apply MeasureTheory.measure_mono
          intro B hB
          obtain ⟨A, hA, -⟩ := hB
          simp [Matrix.det_isEmpty] at hA
      _ ≤ _ := by simp
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  set r : ℝ := ε + (2 * ((n + 1 : ℕ) : ℝ) + 1) / m with hr
  have hr0 : 0 ≤ r := by positivity
  let q : Fin (2 * m + 1) → ℝ := fun t => -1 + ((t : ℕ) : ℝ) / m
  have hq : ∀ t, |q t| ≤ 1 := by
    intro t
    have h1 : ((t : ℕ) : ℝ) ≤ 2 * m := by
      have := t.isLt
      have : (t : ℕ) ≤ 2 * m := by omega
      exact_mod_cast this
    have h2 : ((t : ℕ) : ℝ) / m ≤ 2 := by rw [div_le_iff₀ hm']; linarith
    have h3 : 0 ≤ ((t : ℕ) : ℝ) / m := by positivity
    rw [abs_le]
    constructor <;> simp only [q] <;> linarith
  have hround : ∀ x : ℝ, -1 ≤ x → x ≤ 1 → ∃ t : Fin (2 * m + 1), |x - q t| ≤ 1 / m := by
    intro x hx1 hx2
    have h0 : 0 ≤ (x + 1) * m := mul_nonneg (by linarith) hm'.le
    have ht1 : (⌊(x + 1) * m⌋₊ : ℝ) ≤ (x + 1) * m := Nat.floor_le h0
    have ht2 : (x + 1) * m < ⌊(x + 1) * m⌋₊ + 1 := Nat.lt_floor_add_one _
    have ht3 : ⌊(x + 1) * m⌋₊ < 2 * m + 1 := by
      have : (⌊(x + 1) * m⌋₊ : ℝ) < 2 * m + 1 := by nlinarith
      exact_mod_cast this
    refine ⟨⟨⌊(x + 1) * m⌋₊, ht3⟩, ?_⟩
    show |x - (-1 + (⌊(x + 1) * m⌋₊ : ℝ) / m)| ≤ 1 / m
    rw [abs_le]
    have e1 : (⌊(x + 1) * m⌋₊ : ℝ) / m ≤ x + 1 := by rw [div_le_iff₀ hm']; linarith
    have e2 : x + 1 < (⌊(x + 1) * m⌋₊ : ℝ) / m + 1 / m := by
      rw [← add_div, lt_div_iff₀ hm']; linarith
    constructor <;> linarith
  let C : Fin (n + 1) → (Option (Fin (n + 1)) × Fin n → Fin (2 * m + 1)) →
      Fin (n + 1) → Fin (n + 1) → ℝ :=
    fun k g i => Fin.insertNth (α := fun _ => ℝ) k
      (-∑ l, q (g (some i, l)) * q (g (none, l))) (fun l => q (g (some i, l)))
  have hcover : OMA.S_mo_311350.neighborhood (n + 1) ε ⊆
      ⋃ k, ⋃ g, Metric.closedBall (C k g) r := by
    intro B hB
    obtain ⟨A, hA, hA01, hdist⟩ := hB
    have hBA : ∀ i j, |B i j - A i j| < ε := by
      intro i j
      have := PiLp.dist_apply_le
        (WithLp.toLp 2 (fun p : Fin (n + 1) × Fin (n + 1) => B p.1 p.2) :
          EuclideanSpace ℝ (Fin (n + 1) × Fin (n + 1)))
        (WithLp.toLp 2 (fun p : Fin (n + 1) × Fin (n + 1) => A p.1 p.2)) (i, j)
      rw [PiLp.toLp_apply, PiLp.toLp_apply, Real.dist_eq] at this
      linarith
    obtain ⟨v, hv0, hv⟩ := (Matrix.exists_mulVec_eq_zero_iff (M := A)).2 hA
    obtain ⟨k, -, hk⟩ :=
      Finset.exists_max_image Finset.univ (fun j => |v j|) Finset.univ_nonempty
    have hvk : v k ≠ 0 := by
      intro h
      apply hv0
      funext j
      have := hk j (Finset.mem_univ j)
      rw [h, abs_zero] at this
      exact abs_nonpos_iff.1 this
    set w : Fin (n + 1) → ℝ := fun j => v j / v k with hw
    have hw1 : ∀ j, |w j| ≤ 1 := by
      intro j
      rw [hw, abs_div, div_le_one (abs_pos.2 hvk)]
      exact hk j (Finset.mem_univ j)
    have hwk : w k = 1 := div_self hvk
    have hrow : ∀ i, A i k = -∑ l, A i (k.succAbove l) * w (k.succAbove l) := by
      intro i
      have h1 : ∑ j, A i j * v j = 0 := by
        have := congrFun hv i
        simpa [Matrix.mulVec, dotProduct] using this
      have h2 : ∑ j, A i j * w j = 0 := by
        simp only [hw, mul_div_assoc']
        rw [← Finset.sum_div, h1, zero_div]
      rw [Fin.sum_univ_succAbove _ k, hwk, mul_one] at h2
      linarith
    have hgA : ∀ i j, ∃ t, |A i j - q t| ≤ 1 / m := fun i j =>
      hround _ (by linarith [(hA01 i j).1]) (hA01 i j).2
    have hgw : ∀ j, ∃ t, |w j - q t| ≤ 1 / m := fun j =>
      hround _ (abs_le.1 (hw1 j)).1 (abs_le.1 (hw1 j)).2
    choose tA htA using hgA
    choose tw htw using hgw
    let g : Option (Fin (n + 1)) × Fin n → Fin (2 * m + 1) := fun p =>
      p.1.elim (tw (k.succAbove p.2)) (fun i => tA i (k.succAbove p.2))
    refine Set.mem_iUnion.2 ⟨k, Set.mem_iUnion.2 ⟨g, ?_⟩⟩
    rw [Metric.mem_closedBall, dist_pi_le_iff hr0]
    intro i
    rw [dist_pi_le_iff hr0]
    intro j
    rw [Real.dist_eq]
    have hAC : |A i j - C k g i j| ≤ (2 * ((n + 1 : ℕ) : ℝ) + 1) / m := by
      rcases Fin.eq_self_or_eq_succAbove k j with hjk | ⟨l, rfl⟩
      · rw [hjk]
        simp only [C, Fin.insertNth_apply_same]
        have hterm : ∀ l, |q (g (some i, l)) * q (g (none, l)) -
            A i (k.succAbove l) * w (k.succAbove l)| ≤ 2 / m := by
          intro l
          have e1 : |A i (k.succAbove l) - q (g (some i, l))| ≤ 1 / m := htA i _
          have e2 : |w (k.succAbove l) - q (g (none, l))| ≤ 1 / m := htw _
          have e3 := hq (g (some i, l))
          have e4 := hw1 (k.succAbove l)
          calc |q (g (some i, l)) * q (g (none, l)) - A i (k.succAbove l) * w (k.succAbove l)|
              = |q (g (some i, l)) * (q (g (none, l)) - w (k.succAbove l)) +
                  (q (g (some i, l)) - A i (k.succAbove l)) * w (k.succAbove l)| := by
                congr 1; ring
            _ ≤ |q (g (some i, l))| * |q (g (none, l)) - w (k.succAbove l)| +
                  |q (g (some i, l)) - A i (k.succAbove l)| * |w (k.succAbove l)| := by
                rw [← abs_mul, ← abs_mul]; exact abs_add_le _ _
            _ ≤ 1 * (1 / m) + (1 / m) * 1 := by
                rw [abs_sub_comm (q _) (w _), abs_sub_comm (q _) (A _ _)]
                gcongr
            _ = 2 / m := by ring
        have hsum : |∑ l, (q (g (some i, l)) * q (g (none, l)) -
            A i (k.succAbove l) * w (k.succAbove l))| ≤ ∑ _l : Fin n, 2 / (m : ℝ) :=
          (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun l _ => hterm l)
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum
        have heq : -∑ l, A i (k.succAbove l) * w (k.succAbove l) -
            -∑ l, q (g (some i, l)) * q (g (none, l)) = ∑ l, (q (g (some i, l)) *
              q (g (none, l)) - A i (k.succAbove l) * w (k.succAbove l)) := by
          rw [Finset.sum_sub_distrib]; ring
        rw [hrow i, heq]
        refine hsum.trans ?_
        rw [mul_div_assoc']
        gcongr
        push_cast
        linarith
      · simp only [C, Fin.insertNth_apply_succAbove]
        have e1 : |A i (k.succAbove l) - q (g (some i, l))| ≤ 1 / m := htA i _
        refine e1.trans ?_
        gcongr
        push_cast
        linarith
    calc |B i j - C k g i j| ≤ |B i j - A i j| + |A i j - C k g i j| := abs_sub_le _ _ _
      _ ≤ r := by rw [hr]; linarith [hBA i j]
  have hball : ∀ k g, MeasureTheory.volume (Metric.closedBall (C k g) r) =
      ENNReal.ofReal (2 * r) ^ ((n + 1) * (n + 1)) := by
    intro k g
    rw [MeasureTheory.volume_pi_closedBall _ hr0]
    simp only [Real.volume_pi_closedBall _ hr0, Finset.prod_const, Finset.card_univ,
      Fintype.card_fin]
    rw [ENNReal.ofReal_pow (by positivity), ← pow_mul]
  have hexp : (n + 1) * (n + 1) - 1 = (n + 1 + 1) * n := by
    have : (n + 1) * (n + 1) = (n + 1 + 1) * n + 1 := by ring
    omega
  calc MeasureTheory.volume (OMA.S_mo_311350.neighborhood (n + 1) ε)
      ≤ MeasureTheory.volume (⋃ k, ⋃ g, Metric.closedBall (C k g) r) :=
        MeasureTheory.measure_mono hcover
    _ ≤ ∑ k, ∑ g, MeasureTheory.volume (Metric.closedBall (C k g) r) := by
        refine (MeasureTheory.measure_iUnion_fintype_le _ _).trans ?_
        exact Finset.sum_le_sum fun k _ => MeasureTheory.measure_iUnion_fintype_le _ _
    _ = _ := by
        simp only [hball, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          Fintype.card_fun, Fintype.card_prod, Fintype.card_option, nsmul_eq_mul]
        rw [hexp]
        push_cast
        ring
