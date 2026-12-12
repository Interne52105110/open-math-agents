import OMAStatements.S_mo_394707
import Mathlib

/-!
The custom sums `finSum`/`finSumNat` are the usual `Finset` sums. Part 1 is then
linear algebra (swap of a double sum for the normalisation, linearity for affinity and
convexity, pointwise construction for the inverse-limit universal property). Part 2 uses
`blockDim = 2^n` and the compatibility relation `2 w_{n+1} = w_n` to pin down every level.
Part 3 restricts the quadratic form along `(v,0)` and `(0,v)`; the explicit pure state is the
projection onto `(e_0 + e_3)/√2`, whose restriction is `I/2 = (E_00 + E_11)/2`.
-/

open OMA.S_mo_394707 in
theorem OMA.solution : type_of% @OMA.S_mo_394707.main := by
  have hsum : ∀ (m : ℕ) (g : Fin m → ℚ), finSum m g = ∑ i, g i := by
    intro m
    induction m with
    | zero =>
      intro g
      rw [Fin.sum_univ_zero]
      rfl
    | succ m ih =>
      intro g
      rw [Fin.sum_univ_castSucc, ← ih]
      rfl
  have hsumN : ∀ (m : ℕ) (g : Fin m → ℕ), finSumNat m g = ∑ i, g i := by
    intro m
    induction m with
    | zero =>
      intro g
      rw [Fin.sum_univ_zero]
      rfl
    | succ m ih =>
      intro g
      rw [Fin.sum_univ_castSucc, ← ih]
      rfl
  have extA : ∀ {D : BratteliDiagram} (σ1 σ2 : AFTracialState D),
      (∀ n j, (σ1.level n).weight j = (σ2.level n).weight j) → σ1 = σ2 := by
    intro D σ1 σ2 h
    obtain ⟨l1, c1⟩ := σ1
    obtain ⟨l2, c2⟩ := σ2
    have hl : ∀ n, l1 n = l2 n := by
      intro n
      have hw : (l1 n).weight = (l2 n).weight := funext (h n)
      generalize l1 n = a at hw ⊢
      generalize l2 n = b at hw ⊢
      obtain ⟨wa, _, _⟩ := a
      obtain ⟨wb, _, _⟩ := b
      obtain rfl : wa = wb := hw
      rfl
    obtain rfl : l1 = l2 := funext hl
    rfl
  have aff : ∀ (D : BratteliDiagram) (n : ℕ) (w₁ w₂ : Fin (D.rank (n + 1)) → ℚ) (t : ℚ)
      (j : Fin (D.rank n)),
      pullbackWeight D n (fun i => t * w₁ i + (1 - t) * w₂ i) j =
        t * pullbackWeight D n w₁ j + (1 - t) * pullbackWeight D n w₂ j := by
    intro D n w₁ w₂ t j
    simp only [pullbackWeight, hsum]
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun _ _ => by ring)
  have hbd1 : ∀ n : ℕ, blockDim uhf2Diagram n ⟨0, Nat.zero_lt_one⟩ = 2 ^ n := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [show blockDim uhf2Diagram (n + 1) ⟨0, Nat.zero_lt_one⟩
          = 0 + 2 * blockDim uhf2Diagram n ⟨0, Nat.zero_lt_one⟩ from rfl, ih, zero_add,
        pow_succ, mul_comm]
  have h2 : ∀ j : Fin 2, ((if j = 0 then 2 else 0) + (if j = 1 then 2 else 0) : ℕ) = 2 := by
    decide
  have hbd2 : ∀ (n : ℕ) (j : Fin 2), blockDim twoBranchDiagram n j = 2 ^ n := by
    intro n
    induction n with
    | zero => intro j; rfl
    | succ n ih =>
      intro j
      show finSumNat 2 (fun k : Fin 2 => (if j = k then 2 else 0) *
        blockDim twoBranchDiagram n k) = 2 ^ (n + 1)
      rw [hsumN, Fin.sum_univ_two, ih, ih, ← add_mul, h2 j, pow_succ, mul_comm]
  have hbd2' : ∀ (n : ℕ) (j : Fin (twoBranchDiagram.rank n)),
      blockDim twoBranchDiagram n j = 2 ^ n := fun n j => hbd2 n j
  have h2w : ∀ (w : Fin 2 → ℚ) (j : Fin 2),
      finSum 2 (fun i => ((if i = j then 2 else 0 : ℕ) : ℚ) * w i) = 2 * w j := by
    intro w j
    rw [hsum, Fin.sum_univ_two]
    rcases (Fin.exists_fin_two (p := fun i => i = j)).mp ⟨j, rfl⟩ with rfl | rfl <;> norm_num
  refine ⟨⟨?_, aff, ?_, ?_⟩, ⟨hbd1, ?_, ?_⟩, ⟨?_, ?_, ?_⟩⟩
  -- Part 1a
  · intro D n τ
    refine ⟨fun j => ?_, ?_⟩
    · simp only [pullbackWeight, hsum]
      exact Finset.sum_nonneg (fun i _ => mul_nonneg (Nat.cast_nonneg _) (τ.nonneg i))
    · have hb : ∀ i, (blockDim D (n + 1) i : ℚ) =
          ∑ j, (D.mult n i j : ℚ) * (blockDim D n j : ℚ) := by
        intro i
        rw [show blockDim D (n + 1) i = finSumNat (D.rank n)
            (fun j => D.mult n i j * blockDim D n j) from rfl, hsumN, Nat.cast_sum]
        simp only [Nat.cast_mul]
      have hn := τ.normalized
      rw [hsum] at hn
      simp only [hb] at hn
      rw [← hn, hsum]
      simp only [pullbackWeight, hsum, Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl (fun _ _ => Finset.sum_congr rfl (fun _ _ => by ring))
  -- Part 1c
  · intro D σ₁ σ₂ t ht0 ht1
    refine ⟨⟨fun n => ⟨fun j => t * (σ₁.level n).weight j + (1 - t) * (σ₂.level n).weight j,
      fun j => ?_, ?_⟩, fun n j => ?_⟩, fun n j => rfl⟩
    · exact add_nonneg (mul_nonneg ht0 ((σ₁.level n).nonneg j))
        (mul_nonneg (sub_nonneg.mpr ht1) ((σ₂.level n).nonneg j))
    · have h1 := (σ₁.level n).normalized
      have h2 := (σ₂.level n).normalized
      rw [hsum] at h1 h2 ⊢
      calc ∑ j, (blockDim D n j : ℚ) *
            (t * (σ₁.level n).weight j + (1 - t) * (σ₂.level n).weight j)
          = t * ∑ j, (blockDim D n j : ℚ) * (σ₁.level n).weight j +
              (1 - t) * ∑ j, (blockDim D n j : ℚ) * (σ₂.level n).weight j := by
            rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
            exact Finset.sum_congr rfl (fun _ _ => by ring)
        _ = 1 := by rw [h1, h2]; ring
    · show pullbackWeight D n (fun i => t * (σ₁.level (n + 1)).weight i +
          (1 - t) * (σ₂.level (n + 1)).weight i) j =
        t * (σ₁.level n).weight j + (1 - t) * (σ₂.level n).weight j
      rw [aff, σ₁.compat, σ₂.compat]
  -- Part 1d
  · intro D X f hf
    exact ⟨fun x => ⟨fun n => f n x, fun n j => hf n x j⟩, fun x n => rfl,
      fun u' hu' => funext fun x =>
        extA _ _ (fun n j => congrArg (fun s => s.weight j) (hu' x n))⟩
  -- Part 2b
  · refine ⟨⟨fun n => ⟨fun _ => 1 / ((2 ^ n : ℕ) : ℚ), fun _ => by positivity, ?_⟩,
      fun n j => ?_⟩, fun n => rfl, fun σ' => extA _ _ (fun n j => ?_)⟩
    · change (0 : ℚ) + (blockDim uhf2Diagram n ⟨0, Nat.zero_lt_one⟩ : ℚ) *
          (1 / ((2 ^ n : ℕ) : ℚ)) = 1
      rw [hbd1, zero_add, mul_one_div_cancel (by positivity)]
    · change (0 : ℚ) + ((2 : ℕ) : ℚ) * (1 / ((2 ^ (n + 1) : ℕ) : ℚ)) = 1 / ((2 ^ n : ℕ) : ℚ)
      push_cast
      ring
    · have hj : j = ⟨0, Nat.zero_lt_one⟩ := Fin.ext (by
        have h : j.val < 1 := j.isLt
        show j.val = 0
        omega)
      subst hj
      have hn := (σ'.level n).normalized
      change (0 : ℚ) + (blockDim uhf2Diagram n ⟨0, Nat.zero_lt_one⟩ : ℚ) *
        (σ'.level n).weight ⟨0, Nat.zero_lt_one⟩ = 1 at hn
      rw [hbd1, zero_add] at hn
      change (σ'.level n).weight ⟨0, Nat.zero_lt_one⟩ = 1 / ((2 ^ n : ℕ) : ℚ)
      rw [eq_div_iff (by positivity), mul_comm]
      exact hn
  -- Part 2c
  · intro p hp hp1
    refine ⟨⟨fun n => ⟨fun j => if j.val = 0 then p / ((2 ^ n : ℕ) : ℚ)
        else (1 - p) / ((2 ^ n : ℕ) : ℚ), fun j => ?_, ?_⟩, fun n j => ?_⟩,
      fun n => ⟨rfl, rfl⟩, fun σ' h0' => extA _ _ ?_⟩
    · show 0 ≤ (if j.val = 0 then p / ((2 ^ n : ℕ) : ℚ) else (1 - p) / ((2 ^ n : ℕ) : ℚ))
      split_ifs
      · exact div_nonneg hp (Nat.cast_nonneg _)
      · exact div_nonneg (sub_nonneg.mpr hp1) (Nat.cast_nonneg _)
    · change (0 : ℚ) + (blockDim twoBranchDiagram n ⟨0, Nat.zero_lt_two⟩ : ℚ) *
          (p / ((2 ^ n : ℕ) : ℚ)) + (blockDim twoBranchDiagram n ⟨1, Nat.lt_succ_self 1⟩ : ℚ) *
          ((1 - p) / ((2 ^ n : ℕ) : ℚ)) = 1
      rw [hbd2', hbd2', zero_add, ← mul_add,
        show p / ((2 ^ n : ℕ) : ℚ) + (1 - p) / ((2 ^ n : ℕ) : ℚ) = 1 / ((2 ^ n : ℕ) : ℚ) by ring,
        mul_one_div_cancel (by positivity)]
    · refine (h2w _ j).trans ?_
      show 2 * (if j.val = 0 then p / ((2 ^ (n + 1) : ℕ) : ℚ)
          else (1 - p) / ((2 ^ (n + 1) : ℕ) : ℚ)) =
        (if j.val = 0 then p / ((2 ^ n : ℕ) : ℚ) else (1 - p) / ((2 ^ n : ℕ) : ℚ))
      split_ifs <;> push_cast <;> ring
    · intro n
      induction n with
      | zero =>
        intro j
        rcases j with ⟨_ | _ | j, hj⟩
        · change (σ'.level 0).weight ⟨0, hj⟩ = p / ((2 ^ 0 : ℕ) : ℚ)
          rw [h0']
          norm_num
        · have hn := (σ'.level 0).normalized
          change (0 : ℚ) + (blockDim twoBranchDiagram 0 ⟨0, Nat.zero_lt_two⟩ : ℚ) *
              (σ'.level 0).weight ⟨0, Nat.zero_lt_two⟩ +
              (blockDim twoBranchDiagram 0 ⟨1, Nat.lt_succ_self 1⟩ : ℚ) *
              (σ'.level 0).weight ⟨1, Nat.lt_succ_self 1⟩ = 1 at hn
          rw [hbd2', hbd2', h0'] at hn
          change (σ'.level 0).weight ⟨1, hj⟩ = (1 - p) / ((2 ^ 0 : ℕ) : ℚ)
          norm_num at hn ⊢
          linarith
        · exact absurd (show j + 1 + 1 < 2 from hj) (by omega)
      | succ n ih =>
        intro j
        have hc : 2 * (σ'.level (n + 1)).weight j = (σ'.level n).weight j :=
          (h2w _ j).symm.trans (σ'.compat n j)
        rw [ih j] at hc
        change 2 * (σ'.level (n + 1)).weight j = (if j.val = 0 then p / ((2 ^ n : ℕ) : ℚ)
          else (1 - p) / ((2 ^ n : ℕ) : ℚ)) at hc
        change (σ'.level (n + 1)).weight j = (if j.val = 0 then p / ((2 ^ (n + 1) : ℕ) : ℚ)
          else (1 - p) / ((2 ^ (n + 1) : ℕ) : ℚ))
        split_ifs at hc ⊢ <;> push_cast at hc ⊢ <;> linear_combination hc / 2
  -- Part 3a
  · rintro B ⟨hs, hpsd, htr⟩
    have p00 : pullbackMat B 0 0 = B 0 0 + B 2 2 := rfl
    have p01 : pullbackMat B 0 1 = B 0 1 + B 2 3 := rfl
    have p10 : pullbackMat B 1 0 = B 1 0 + B 3 2 := rfl
    have p11 : pullbackMat B 1 1 = B 1 1 + B 3 3 := rfl
    refine ⟨?_, ?_, ?_⟩
    · refine Fin.forall_fin_two.mpr ⟨Fin.forall_fin_two.mpr ⟨rfl, ?_⟩,
        Fin.forall_fin_two.mpr ⟨?_, rfl⟩⟩
      · rw [p01, p10, hs 0 1, hs 2 3]
      · rw [p01, p10, hs 0 1, hs 2 3]
    · intro v
      have h1 := hpsd ![v 0, v 1, 0, 0]
      have h2 := hpsd ![0, 0, v 0, v 1]
      simp [hsum, Fin.sum_univ_four, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons] at h1 h2
      simp only [hsum, Fin.sum_univ_two]
      rw [p00, p01, p10, p11]
      linarith
    · simp only [tr2, tr4, hsum, Fin.sum_univ_two, Fin.sum_univ_four] at htr ⊢
      rw [p00, p11]
      linarith
  -- Part 3b
  · intro B₁ B₂ t i j
    simp only [pullbackMat]
    ring
  -- Part 3c
  · refine ⟨![![1 / 2, 0, 0, 1 / 2], ![0, 0, 0, 0], ![0, 0, 0, 0], ![1 / 2, 0, 0, 1 / 2]],
      ![![1, 0], ![0, 0]], ![![0, 0], ![0, 1]],
      ⟨⟨?_, ?_, ?_⟩, ?_⟩, ?_, ⟨⟨?_, ?_, ?_⟩, ?_⟩, ⟨⟨?_, ?_, ?_⟩, ?_⟩, ?_, ?_⟩
    · intro i j
      fin_cases i <;> fin_cases j <;> rfl
    · intro v
      simp [hsum, Fin.sum_univ_four, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
      nlinarith [sq_nonneg (v 0 + v 3)]
    · norm_num [tr4, hsum, Fin.sum_univ_four, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
    · funext i k
      fin_cases i <;> fin_cases k <;> norm_num [mul4, hsum, Fin.sum_univ_four, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
    · intro h
      have := congrFun (congrFun h.2 0) 0
      norm_num [mul2, hsum, Fin.sum_univ_two, pullbackMat, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons] at this
    · intro i j
      fin_cases i <;> fin_cases j <;> rfl
    · intro v
      have e : finSum 2 (fun i => finSum 2 (fun j =>
          v i * (![![1, 0], ![0, 0]] : Mat2) i j * v j)) = v 0 * v 0 := by
        simp [hsum, Fin.sum_univ_two]
      exact (mul_self_nonneg (v 0)).trans_eq e.symm
    · norm_num [tr2, hsum, Fin.sum_univ_two]
    · funext i k
      fin_cases i <;> fin_cases k <;> norm_num [mul2, hsum, Fin.sum_univ_two]
    · intro i j
      fin_cases i <;> fin_cases j <;> rfl
    · intro v
      have e : finSum 2 (fun i => finSum 2 (fun j =>
          v i * (![![0, 0], ![0, 1]] : Mat2) i j * v j)) = v 1 * v 1 := by
        simp [hsum, Fin.sum_univ_two]
      exact (mul_self_nonneg (v 1)).trans_eq e.symm
    · norm_num [tr2, hsum, Fin.sum_univ_two]
    · funext i k
      fin_cases i <;> fin_cases k <;> norm_num [mul2, hsum, Fin.sum_univ_two]
    · intro h
      have := congrFun (congrFun h 0) 0
      norm_num at this
    · intro i j
      fin_cases i <;> fin_cases j <;> norm_num [pullbackMat, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
