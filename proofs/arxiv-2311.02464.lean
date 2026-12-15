import OMAStatements.S_arxiv_2311_02464
import Mathlib

/-!
Use a rare run of long steps followed by short ones. On this event the
selected point is at three quarters. Couple the field to this run by
narrowing its midpoint distribution only there. The density bound scales
with the event probability, while the error can equal that probability.
-/

open OMA.S_arxiv_2311_02464 MeasureTheory ProbabilityTheory Set in
theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_2311_02464.main) := by
  classical
  rintro ⟨C,hC,H⟩
  revert H
  obtain ⟨k,hk⟩ := exists_nat_gt (C + 10000)
  have hk' : (10000 : ℝ) < k := by linarith
  have hk0 : 0 < (k : ℝ) := by linarith
  have kn : 0 < k := by exact_mod_cast hk0
  let half : unitInterval := ⟨1/2, by constructor <;> norm_num⟩
  let coin := bernoulliMeasure true false half
  let ν := Measure.infinitePi (fun _ : ℕ => coin)
  let uni : Measure ℝ := volume.restrict (Ioc 0 1)
  have huni : IsProbabilityMeasure uni := ⟨by simp [uni]⟩
  let μ := ν.prod uni
  let B := fun i : ℕ => fun w : (ℕ → Bool) × ℝ => w.1 i
  have bm (i) : Measurable (B i) := (measurable_pi_apply i).comp measurable_fst
  have law (i) : μ.map (B i) = coin := by
    change μ.map (Function.eval i ∘ Prod.fst) = _
    rw [← Measure.map_map (measurable_pi_apply i) measurable_fst]
    simp [μ, ν, Measure.infinitePi_map_eval]
  have bi : iIndepFun B μ := by
    rw [iIndepFun_iff_map_fun_eq_infinitePi_map bm]
    simp_rw [law]
    exact measurePreserving_fst.map_eq
  let a := 1 / (4 * (k : ℝ))
  have ha : 0 < a := by unfold a; positivity
  have ka : (k : ℝ) * a = 1 / 4 := by unfold a; field_simp
  let f : Bool → ℝ := fun b => if b then 3*a else a
  have fm : Measurable f := measurable_of_finite _
  let θ := fun i => f ∘ B i
  have tm (i) : Measurable (θ i) := fm.comp (bm i)
  have ti : iIndepFun θ μ := bi.comp (fun _ => f) (fun _ => fm)
  have tl (i) : μ.map (θ i) = μ.map (θ 0) := by
    unfold θ
    rw [← Measure.map_map fm (bm i), ← Measure.map_map fm (bm 0), law, law]
  have te (i) : ∫ w, θ i w ∂μ = 1 / (2 * (k : ℝ)) := by
    rw [show (∫ w, θ i w ∂μ) = ∫ b, f b ∂μ.map (B i) from
      (integral_map (bm i).aemeasurable fm.aestronglyMeasurable).symm, law]
    unfold coin
    rw [integral_bernoulliMeasure]
    simp only [half, f, if_true, Bool.false_eq_true, if_false, smul_eq_mul, a]
    ring
  have tb (i) (w) : a ≤ θ i w ∧ θ i w ≤ 3*a := by
    simp only [θ, Function.comp_apply, f]
    split <;> constructor <;> linarith
  have bound (i) (w) : 0 < θ i w ∧ θ i w ≤ 2 / (2 * (k : ℝ)) := by
    refine ⟨ha.trans_le (tb i w).1, (tb i w).2.trans ?_⟩
    rw [le_div_iff₀ (by positivity)]
    nlinarith
  have inc (w) : StrictMono (fun j => arrival θ j w) := by
    apply strictMono_nat_of_lt_succ
    intro j
    simp only [arrival, Finset.sum_range_succ]
    exact lt_add_of_pos_right _ (bound j w).1
  have cross (w) : ∃ j, 1 < arrival θ (j+1) w := by
    refine ⟨4*k, ?_⟩
    calc
      1 < ∑ _i ∈ Finset.range (4*k+1), a := by
        simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_add,
          Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
        nlinarith
      _ ≤ _ := Finset.sum_le_sum fun i _ => (tb i w).1
  let M := fun w => Nat.find (cross w)
  have mm : Measurable M := by
    apply measurable_find cross
    intro j
    apply measurableSet_lt measurable_const
    unfold arrival
    exact Finset.measurable_fun_sum _ fun i _ => tm i
  have stop (w) : 0 < M w ∧ arrival θ (M w) w ≤ 1 ∧ 1 < arrival θ (M w + 1) w := by
    have h : 1 < arrival θ (M w + 1) w := Nat.find_spec (cross w)
    have pos : 0 < M w := by
      by_contra! hz
      rw [show M w = 0 by omega] at h
      simp [arrival] at h
      have := (bound 0 w).2
      have hu : 2 / (2 * (k : ℝ)) ≤ 1 := (div_le_iff₀ (by positivity)).mpr (by linarith)
      linarith
    refine ⟨pos, ?_, h⟩
    have hmin := Nat.find_min (cross w) (show M w - 1 < M w by omega)
    rw [Nat.sub_add_cancel pos] at hmin
    exact le_of_not_gt hmin
  let S := Finset.range (k+k)
  let T : ℕ → Set Bool := fun i : ℕ => {decide (i < k)}
  let E := Set.pi (↑S : Set ℕ) T
  have em : MeasurableSet E := MeasurableSet.pi S.countable_toSet (fun i _ => measurableSet_singleton _)
  let p := ν.real E
  have pp : 0 < p := by
    apply ENNReal.toReal_pos _ (measure_ne_top ν E)
    unfold ν E
    rw [Measure.infinitePi_pi _ (fun i _ => measurableSet_singleton _)]
    apply Finset.prod_ne_zero_iff.mpr
    intro i _
    have ht : 0 < coin.real (T i) := by
      unfold coin T
      rw [bernoulliMeasure_real_apply half (measurableSet_singleton _)]
      by_cases h : i < k
      · simp only [h, decide_true, mem_singleton_iff, Bool.false_eq_true, if_true, if_false]
        change (0 : ℝ) < 1 / 2
        norm_num
      · simp only [h, decide_false, mem_singleton_iff, Bool.true_eq_false, if_true, if_false]
        change (0 : ℝ) < 1 - 1 / 2
        norm_num
    intro he
    change coin (T i) = 0 at he
    simp [measureReal_def, he] at ht
  have small : p ≤ 1 := measureReal_le_one
  have sample (w : (ℕ → Bool) × ℝ) (hw : w.1 ∈ E) :
      arrival θ ((M w - 1) / 2 + 1) w = 3/4 := by
    have val (i : ℕ) (hi : i < k+k) : θ i w = if i < k then 3*a else a := by
      have bit : B i w = decide (i < k) := hw i (Finset.mem_range.mpr hi)
      simp [θ, bit, f]
    have firstSum : arrival θ k w = 3/4 := by
      unfold arrival
      rw [Finset.sum_congr (s₁ := Finset.range k) (f := fun i => θ i w) rfl (g := fun _ => 3*a) (fun i hi => by
        have h := Finset.mem_range.mp hi
        rw [val i (by omega), if_pos h])]
      simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      nlinarith
    have total : arrival θ (k+k) w = 1 := by
      unfold arrival at firstSum ⊢
      rw [Finset.sum_range_add, firstSum, Finset.sum_congr (s₁ := Finset.range k) (f := fun i => θ (k+i) w) rfl
        (g := fun _ => a) (fun i hi => by
          have h := Finset.mem_range.mp hi
          rw [val (k+i) (by omega), if_neg (by omega)])]
      simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      linarith
    have le : M w ≤ k+k := (inc w).le_iff_le.mp ((stop w).2.1.trans_eq total.symm)
    have lt : k+k < M w + 1 := (inc w).lt_iff_lt.mp (total.trans_lt (stop w).2.2)
    rw [show (M w - 1) / 2 + 1 = k by omega, firstSum]
  let U := fun t : ℝ => if t ∈ Ioc (0 : ℝ) 1 then t else 1
  have um : Measurable U := Measurable.ite measurableSet_Ioc measurable_id measurable_const
  have ub (t) : 0 < U t ∧ U t ≤ 1 := by
    unfold U
    split
    · exact ‹t ∈ Ioc (0 : ℝ) 1›
    · norm_num
  let Y := fun w : (ℕ → Bool) × ℝ => if w.1 ∈ E then U w.2 / 4 else U w.2 / p
  have ym : Measurable Y := by
    unfold Y
    apply Measurable.ite (measurable_fst em) <;> fun_prop
  have yb (w) : 0 < Y w ∧ Y w ≤ 1 / p := by
    have hu := ub w.2
    unfold Y
    split
    · exact ⟨div_pos hu.1 (by norm_num), div_le_div₀ (by norm_num) hu.2 pp (by linarith)⟩
    · exact ⟨div_pos hu.1 pp, div_le_div_of_nonneg_right hu.2 pp.le⟩
  let X := fun z : ℝ × ((ℕ → Bool) × ℝ) => Y z.2 - |z.1 - 1/2|
  have xm : Measurable X := by unfold X; fun_prop
  have xb (r : ℝ) (hr : r ∈ Icc (0 : ℝ) 1) (w) : |X (r,w)| ≤ 1 / p + 1 := by
    have hy := yb w
    change abs (Y w - |r - 1/2|) ≤ _
    have hb : |r-1/2| ≤ 1 := abs_le.mpr ⟨by linarith [hr.1], by linarith [hr.2]⟩
    exact abs_le.mpr ⟨by linarith, by linarith [abs_nonneg (r-1/2)]⟩
  have xl (r : ℝ) (_ : r ∈ Icc (0 : ℝ) 1) (t : ℝ) (_ : t ∈ Icc (0 : ℝ) 1) (w) :
      |X (r,w) - X (t,w)| ≤ 1 * |r-t| := by
    change |Y w - |r-1/2| - (Y w - |t-1/2|)| ≤ _
    rw [sub_sub_sub_cancel_left, abs_sub_comm, one_mul]
    simpa only [sub_sub_sub_cancel_right] using abs_abs_sub_abs_le_abs_sub (r-1/2) (t-1/2)
  have mid (w) : X (1/2,w) = Y w := by simp [X]
  have density (u v : ℝ) (huv : u ≤ v) :
      μ.real {w | X (1/2,w) ∈ Ioc u v} ≤ 5*p*(v-u) := by
    let A := fun c : ℝ => U ⁻¹' Ioc (u*c) (v*c)
    have size (c : ℝ) (hc : 0 < c) : uni.real (A c) ≤ c*(v-u) := by
      unfold uni A
      rw [measureReal_restrict_apply (um measurableSet_Ioc)]
      calc
        _ ≤ volume.real (Ioc (u*c) (v*c)) := by
          refine measureReal_mono ?_ (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top)
          rintro t ⟨ht,ht'⟩
          simpa only [mem_preimage, U, if_pos ht'] using ht
        _ = _ := by rw [Real.volume_real_Ioc_of_le (by gcongr)]; ring
    have sub : {w | X (1/2,w) ∈ Ioc u v} ⊆ (E ×ˢ A 4) ∪ (univ ×ˢ A p) := by
      intro w hw
      change X (1/2,w) ∈ Ioc u v at hw
      rw [mid] at hw
      unfold Y at hw
      split at hw
      · exact Or.inl ⟨by assumption, (lt_div_iff₀ (by norm_num : (0 : ℝ) < 4)).mp hw.1,
          (div_le_iff₀ (by norm_num : (0 : ℝ) < 4)).mp hw.2⟩
      · exact Or.inr ⟨mem_univ _, (lt_div_iff₀ pp).mp hw.1, (div_le_iff₀ pp).mp hw.2⟩
    refine (measureReal_mono sub).trans ((measureReal_union_le _ _).trans ?_)
    unfold μ
    rw [measureReal_prod_prod, measureReal_prod_prod, probReal_univ, one_mul]
    change p * _ + _ ≤ _
    linarith [mul_le_mul_of_nonneg_left (size 4 (by norm_num)) pp.le, size p pp]
  have zero : OMA.S_arxiv_2311_02464.cdf μ (fun w => X (1/2,w)) 0 = 0 := by
    have he : {w | X (1/2,w) ≤ 0} = ∅ := by
      apply Set.eq_empty_of_forall_notMem
      intro w
      change ¬ X (1/2,w) ≤ 0
      rw [mid]
      exact (yb w).1.not_ge
    change μ.real {w | X (1/2,w) ≤ 0} = 0
    rw [he, measureReal_empty]
  have lower : p ≤ OMA.S_arxiv_2311_02464.cdf μ
      (fun w => X (arrival θ ((M w - 1) / 2 + 1) w,w)) 0 := by
    have h : p = μ.real (E ×ˢ univ) := by simp [p, μ]
    rw [h]
    unfold OMA.S_arxiv_2311_02464.cdf
    refine measureReal_mono ?_ (measure_ne_top μ _)
    intro w hw
    change Y w - |arrival θ ((M w - 1) / 2 + 1) w - 1/2| ≤ 0
    rw [sample w hw.1]
    unfold Y
    rw [if_pos hw.1, abs_of_pos (by norm_num : (0:ℝ) < 3/4 - 1/2)]
    linarith [(ub w.2).2]
  intro H
  have err := H _ μ (2 * k) 1 (5*p) (1/p+1) θ M X (by positivity) (by norm_num)
    (by positivity) (by positivity) tm ti tl te bound mm stop xm xb xl density 0 (1/p)
    (by positivity)
  let A := 1 * (2 / (2 * (k : ℝ))) * Real.sqrt ((2 * k + 1) / 4 + C)
  have Ap : 0 ≤ A := by unfold A; positivity
  have Al : A < 1 / 20 := by
    have h : Real.sqrt ((2 * k + 1) / 4 + C) < (k : ℝ) / 20 := by
      apply (Real.sqrt_lt (by positivity) (by positivity)).mpr
      nlinarith [mul_pos hk0 (sub_pos.mpr hk')]
    unfold A
    rw [one_mul, div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
    linarith
  change |OMA.S_arxiv_2311_02464.cdf μ (fun w => X (1/2,w)) 0 -
    OMA.S_arxiv_2311_02464.cdf μ (fun w => X (arrival θ ((M w - 1) / 2 + 1) w,w)) 0| ≤
    A^2 / (1/p)^2 + 2*(5*p)*A at err
  rw [zero, zero_sub, abs_neg, abs_of_pos (pp.trans_le lower)] at err
  have imp : p ≤ A^2 / (1/p)^2 + 2*(5*p)*A := lower.trans err
  rw [one_div, inv_pow, div_inv_eq_mul] at imp
  have hsq : A^2 * p^2 ≤ (1/20 : ℝ)^2 * p := by
    exact mul_le_mul (pow_le_pow_left₀ Ap Al.le 2) (by nlinarith [mul_le_mul_of_nonneg_left small pp.le])
      (sq_nonneg _) (sq_nonneg _)
  nlinarith [mul_lt_mul_of_pos_right Al pp]
