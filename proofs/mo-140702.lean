import OMAStatements.S_mo_140702
import Mathlib

/-!
Partition by the first differing digit. The mass of a cylinder is a monomial
in the two digit probabilities. Its integral is a beta value, which simplifies
by the factorial formula for binomial coefficients.
-/

open OMA.S_mo_140702 MeasureTheory ProbabilityTheory Set in
open scoped ENNReal in
theorem OMA.solution : type_of% @OMA.S_mo_140702.main := by
  intro w
  classical
  let E := fun n : ℕ => {v : ℕ → Bool | v n = false ∧ w n = true ∧ ∀ j < n, v j = w j}
  let t := fun n j : ℕ => ({if j = n then false else w j} : Set Bool)
  have cyl (n : ℕ) (h : w n = true) :
      E n = Set.pi (↑(Finset.range (n+1)) : Set ℕ) (t n) := by
    ext v
    constructor
    · rintro ⟨hv, _, he⟩ j hj
      have hj' := Finset.mem_range.mp hj
      change v j = if j = n then false else w j
      split
      · subst j; exact hv
      · exact he j (by omega)
    · intro hv
      refine ⟨?_, h, ?_⟩
      · simpa [t] using hv n (Finset.mem_range.mpr (Nat.lt_succ_self n))
      · intro j hj
        simpa [t, hj.ne] using hv j (Finset.mem_range.mpr (by omega))
  have empty (n : ℕ) (h : w n ≠ true) : E n = ∅ := by ext; simp [E, h]
  have meas (n : ℕ) : MeasurableSet (E n) := by
    by_cases h : w n = true
    · rw [cyl n h]
      exact MeasurableSet.pi (Finset.countable_toSet _) (fun _ _ => measurableSet_singleton _)
    · rw [empty n h]; exact MeasurableSet.empty
  have dj : Pairwise (fun i j => Disjoint (E i) (E j)) := by
    intro i j hij
    rw [Set.disjoint_left]
    rintro v ⟨hi, wi, ei⟩ ⟨hj, wj, ej⟩
    rcases lt_or_gt_of_ne hij with h | h
    · exact Bool.false_ne_true (hi.symm.trans ((ej i h).trans wi))
    · exact Bool.false_ne_true (hj.symm.trans ((ei j h).trans wj))
  have bound (n : ℕ) : earlierOnes w n ≤ n := by
    unfold earlierOnes
    exact (Finset.card_filter_le _ _).trans (Finset.card_range n).le
  let F := fun (n : ℕ) (p : ℝ) => if w n = true then
    ENNReal.ofReal (p ^ earlierOnes w n * (1-p) ^ (n+1-earlierOnes w n)) else 0
  have mass (p : ℝ) (hp : p ∈ Ioo (0 : ℝ) 1) (n : ℕ) : biasedDigits p (E n) = F n p := by
    unfold F
    split
    next h =>
      let q := Set.projIcc 0 1 zero_le_one p
      let μ := bernoulliMeasure true false q
      have hq : (q : ℝ) = p := by
        unfold q
        rw [Set.projIcc_of_mem zero_le_one (show p ∈ Icc (0 : ℝ) 1 from ⟨hp.1.le, hp.2.le⟩)]
      have ht : μ {true} = ENNReal.ofReal p := by
        rw [← hq, ← bernoulliMeasure_real_apply_of_mem_of_notMem q
          (measurableSet_singleton true) (x := true) (y := false) rfl (by simp)]
        exact (ENNReal.ofReal_toReal (measure_ne_top μ _)).symm
      have hf : μ {false} = ENNReal.ofReal (1-p) := by
        rw [← hq, ← bernoulliMeasure_real_apply_of_notMem_of_mem q
          (measurableSet_singleton false) (x := true) (y := false) (by simp) rfl]
        exact (ENNReal.ofReal_toReal (measure_ne_top μ _)).symm
      have pref (k : ℕ) : (∏ j ∈ Finset.range k, μ {w j}) =
          ENNReal.ofReal p ^ earlierOnes w k * ENNReal.ofReal (1-p) ^ (k-earlierOnes w k) := by
        induction k with
        | zero => simp [earlierOnes]
        | succ k ih =>
          rw [Finset.prod_range_succ, ih]
          have hk := bound k
          cases e : w k with
          | false =>
            have c : earlierOnes w (k+1) = earlierOnes w k := by
              simp [earlierOnes, Finset.range_add_one, Finset.filter_insert, e]
            rw [hf, c, show k+1-earlierOnes w k = k-earlierOnes w k+1 by omega,
              pow_succ, mul_assoc]
          | true =>
            have c : earlierOnes w (k+1) = earlierOnes w k + 1 := by
              simp [earlierOnes, Finset.range_add_one, Finset.filter_insert, e]
            rw [ht, c, Nat.add_sub_add_right, pow_succ, mul_right_comm]
      rw [cyl n h, biasedDigits, Measure.infinitePi_pi _ (fun _ _ => measurableSet_singleton _)]
      change (∏ j ∈ Finset.range (n+1), μ (t n j)) = _
      rw [Finset.prod_range_succ, show t n n = {false} by simp [t], hf,
        show (∏ j ∈ Finset.range n, μ (t n j)) = ∏ j ∈ Finset.range n, μ {w j} from Finset.prod_congr rfl
          (show ∀ j ∈ Finset.range n, μ (t n j) = μ {w j} from
            fun j hj => by simp [t, (Finset.mem_range.mp hj).ne]), pref,
        ENNReal.ofReal_mul (pow_nonneg hp.1.le _), ENNReal.ofReal_pow hp.1.le,
        ENNReal.ofReal_pow (sub_nonneg.mpr hp.2.le),
        show n+1-earlierOnes w n = n-earlierOnes w n+1 by have := bound n; omega,
        pow_succ, mul_assoc]
    next h => rw [empty n h, measure_empty]
  have total : lexBelow w = ⋃ n, E n := by ext; simp [lexBelow, E]
  rw [← Measure.restrict_congr_set (Ioo_ae_eq_Ioc' (μ := volume) (a := (0 : ℝ))
    (b := 1) (measure_singleton _)), total]
  have splitMass (p : ℝ) (hp : p ∈ Ioo (0 : ℝ) 1) :
      biasedDigits p (⋃ n, E n) = ∑' n, F n p := by
    rw [measure_iUnion dj meas]
    exact tsum_congr (mass p hp)
  rw [setLIntegral_congr_fun measurableSet_Ioo splitMass,
    lintegral_tsum (f := F) (by intro i; unfold F; split <;> fun_prop)]
  apply tsum_congr
  intro n
  by_cases hw : w n = true
  · simp only [F, if_pos hw]
    let k := earlierOnes w n
    let l := n+1-k
    have hk : k ≤ n+1 := (bound n).trans (Nat.le_succ n)
    have hkl : k + l = n + 1 := Nat.add_sub_of_le hk
    let B := ProbabilityTheory.beta (k+1) (l+1)
    have hB : 0 < B := beta_pos (by positivity) (by positivity)
    have val : B = (((n+2 : ℕ) : ℝ) * ((n+1).choose k : ℝ))⁻¹ := by
      unfold B ProbabilityTheory.beta
      rw [show (k : ℝ) + 1 + (l + 1) = ((n+2 : ℕ) : ℝ) + 1 by
            have hh : (k : ℝ) + l = n + 1 := by exact_mod_cast hkl
            push_cast; linarith,
          Real.Gamma_nat_eq_factorial, Real.Gamma_nat_eq_factorial, Real.Gamma_nat_eq_factorial]
      have hc := Nat.choose_pos hk
      rw [← one_div, div_eq_div_iff (by positivity) (by positivity), one_mul]
      exact_mod_cast (show k.factorial * l.factorial * ((n+2) * (n+1).choose k) =
        (n+2).factorial by
          rw [Nat.factorial_succ (n+1), ← Nat.choose_mul_factorial_mul_factorial hk]
          unfold l
          ring)
    have h := lintegral_betaPDF_eq_one (α := (k : ℝ)+1) (β := (l : ℝ)+1)
      (by positivity) (by positivity)
    rw [lintegral_betaPDF] at h
    simp only [add_sub_cancel_right, Real.rpow_natCast] at h
    calc
      _ = ENNReal.ofReal B := by
        rw [val, ENNReal.ofReal_inv_of_pos (by have := Nat.choose_pos hk; positivity),
          ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_natCast, ENNReal.ofReal_natCast]
      _ = _ := by
        rw [← mul_one (ENNReal.ofReal B), ← h, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        apply lintegral_congr
        intro p
        rw [← ENNReal.ofReal_mul hB.le]
        change ENNReal.ofReal (B * (1 / B * p ^ k * (1-p) ^ l)) = ENNReal.ofReal (p ^ k * (1-p) ^ l)
        rw [← mul_assoc, ← mul_assoc, mul_one_div_cancel hB.ne', one_mul]
  · simp [F, hw]
