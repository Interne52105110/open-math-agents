import OMAStatements.S_mo_481899
import Mathlib

/-!
For `0 < t ≤ 1` the ReLU `φ_t = max(t - x, 0)` satisfies `∫_[0,1] φ_t^2 = t^3 / 3`.
Part 1: `w = (3 / t^2) φ_t` gives `∫ φ_t w = t = φ_t(0)` and `∫ w^2 = 3 / t`, large for small `t`.
Part 2: take `t_i = s / (i + 1)` with `s = 1 / (|C| n + 2)`. Linear independence: evaluating at
`s / (j + 2)` gives an upper triangular matrix with positive diagonal. Lower bound: expanding
`0 ≤ ∫ (w - λ φ_{t_0})^2` with `λ = 3 / s^2` gives `∫ w^2 ≥ 3 / s > C n`.
-/

theorem OMA.solution : type_of% @OMA.S_mo_481899.main := by
  have hc : ∀ t : ℝ, Continuous (OMA.S_mo_481899.reluRidge t) := by
    intro t
    unfold OMA.S_mo_481899.reluRidge
    fun_prop
  have hnn : ∀ t x : ℝ, 0 ≤ OMA.S_mo_481899.reluRidge t x := fun t x => le_max_right _ _
  have hval : ∀ t x : ℝ, x ≤ t → OMA.S_mo_481899.reluRidge t x = t - x := by
    intro t x hx
    rw [OMA.S_mo_481899.reluRidge, max_eq_left (by linarith)]
    ring
  have hzero : ∀ t x : ℝ, t ≤ x → OMA.S_mo_481899.reluRidge t x = 0 := by
    intro t x hx
    rw [OMA.S_mo_481899.reluRidge, max_eq_right (by linarith)]
  have hint : ∀ t : ℝ, 0 < t → t ≤ 1 →
      ∫ x in Set.Icc (0 : ℝ) 1, (OMA.S_mo_481899.reluRidge t x) ^ 2 = t ^ 3 / 3 := by
    intro t ht0 ht1
    have hcs : Continuous (fun x => (OMA.S_mo_481899.reluRidge t x) ^ 2) := (hc t).pow 2
    rw [MeasureTheory.integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le zero_le_one,
      ← intervalIntegral.integral_add_adjacent_intervals (hcs.intervalIntegrable 0 t)
        (hcs.intervalIntegrable t 1)]
    have h1 : ∫ x in (0 : ℝ)..t, (OMA.S_mo_481899.reluRidge t x) ^ 2
        = ∫ x in (0 : ℝ)..t, (t - x) ^ 2 := by
      apply intervalIntegral.integral_congr
      intro x hx
      rw [Set.uIcc_of_le ht0.le] at hx
      simp only [hval t x hx.2]
    have h2 : ∫ x in t..1, (OMA.S_mo_481899.reluRidge t x) ^ 2 = ∫ x in t..1, (0 : ℝ) := by
      apply intervalIntegral.integral_congr
      intro x hx
      rw [Set.uIcc_of_le ht1] at hx
      simp [hzero t x hx.1]
    rw [h1, h2, intervalIntegral.integral_zero,
      intervalIntegral.integral_comp_sub_left (fun x => x ^ 2) t, sub_self, sub_zero,
      integral_pow]
    ring
  refine ⟨?_, ?_⟩
  · intro C
    obtain ⟨t, ht⟩ : ∃ t : ℝ, t = 1 / (|C| + 4) := ⟨_, rfl⟩
    have ht0 : 0 < t := by rw [ht]; positivity
    have ht1 : t < 1 := by
      rw [ht, div_lt_one (by positivity)]
      linarith [abs_nonneg C]
    have hti : t⁻¹ = |C| + 4 := by rw [ht, one_div, inv_inv]
    have ht2 : t ≠ 0 := ht0.ne'
    refine ⟨t, (3 / t ^ 2) • OMA.S_mo_481899.reluRidge t, ht0, ht1, hc t, hnn t, ?_, ?_, ?_, ?_⟩
    · intro h
      have h0 := congrFun h 0
      rw [hval t 0 ht0.le, Pi.zero_apply] at h0
      linarith
    · exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton _))
    · have e : ∀ x, OMA.S_mo_481899.reluRidge t x * ((3 / t ^ 2) • OMA.S_mo_481899.reluRidge t) x
          = 3 / t ^ 2 * (OMA.S_mo_481899.reluRidge t x) ^ 2 := by
        intro x
        simp only [Pi.smul_apply, smul_eq_mul]
        ring
      simp_rw [e]
      rw [MeasureTheory.integral_const_mul, hint t ht0 ht1.le, hval t 0 ht0.le]
      linear_combination (t * (t * t⁻¹ + 1)) * (mul_inv_cancel₀ ht2)
    · have e : ∀ x, ((3 / t ^ 2) • OMA.S_mo_481899.reluRidge t) x ^ 2
          = (3 / t ^ 2) ^ 2 * (OMA.S_mo_481899.reluRidge t x) ^ 2 := by
        intro x
        simp only [Pi.smul_apply, smul_eq_mul]
        ring
      simp_rw [e]
      rw [MeasureTheory.integral_const_mul, hint t ht0 ht1.le]
      have key : (3 / t ^ 2) ^ 2 * (t ^ 3 / 3) = 3 * t⁻¹ := by
        linear_combination (3 * t⁻¹ * ((t * t⁻¹) ^ 2 + t * t⁻¹ + 1)) * (mul_inv_cancel₀ ht2)
      rw [key, hti]
      linarith [le_abs_self C, abs_nonneg C]
  · intro C n hn
    obtain ⟨s, hs⟩ : ∃ s : ℝ, s = 1 / (|C| * n + 2) := ⟨_, rfl⟩
    have hCn : 0 ≤ |C| * n := mul_nonneg (abs_nonneg C) (Nat.cast_nonneg n)
    have hs0 : 0 < s := by rw [hs]; positivity
    have hs1 : s ≤ 1 / 2 := by
      rw [hs]
      exact one_div_le_one_div_of_le (by norm_num) (by linarith)
    have hsi : s⁻¹ = |C| * n + 2 := by rw [hs, one_div, inv_inv]
    obtain ⟨t, ht⟩ : ∃ t : Fin n → ℝ, t = fun i : Fin n => s / (((i : ℕ) : ℝ) + 1) := ⟨_, rfl⟩
    refine ⟨t, ?_, fun i => ⟨hc _, hnn _⟩, ?_, ?_⟩
    · intro i j hij
      have hij' : s / (((i : ℕ) : ℝ) + 1) = s / (((j : ℕ) : ℝ) + 1) := by
        rw [ht] at hij
        exact hij
      rw [div_eq_div_iff (by positivity) (by positivity)] at hij'
      have h2 := mul_left_cancel₀ hs0.ne' hij'
      have h3 : ((j : ℕ) : ℝ) = (i : ℕ) := by linarith
      exact (Fin.ext (by exact_mod_cast h3)).symm
    · have hp : ∀ j : Fin n, s / (((j : ℕ) : ℝ) + 2) ∈ Set.Icc (0 : ℝ) 1 := by
        intro j
        have hj : (1 : ℝ) ≤ ((j : ℕ) : ℝ) + 2 := by linarith [(Nat.cast_nonneg (j : ℕ) : (0 : ℝ) ≤ _)]
        exact ⟨by positivity, (div_le_self hs0.le hj).trans (by linarith)⟩
      apply LinearIndependent.of_comp
        (LinearMap.pi (fun j : Fin n => LinearMap.proj (R := ℝ) (φ := fun _ : Set.Icc (0 : ℝ) 1 => ℝ)
          (⟨s / (((j : ℕ) : ℝ) + 2), hp j⟩ : Set.Icc (0 : ℝ) 1)))
      obtain ⟨M, hM⟩ : ∃ M : Matrix (Fin n) (Fin n) ℝ,
          M = Matrix.of fun (i j : Fin n) => OMA.S_mo_481899.reluRidge (t i) (s / (((j : ℕ) : ℝ) + 2)) :=
        ⟨_, rfl⟩
      have hcomp : (⇑(LinearMap.pi (fun j : Fin n => LinearMap.proj (R := ℝ)
          (φ := fun _ : Set.Icc (0 : ℝ) 1 => ℝ)
          (⟨s / (((j : ℕ) : ℝ) + 2), hp j⟩ : Set.Icc (0 : ℝ) 1))) ∘
          fun i : Fin n => fun x : Set.Icc (0 : ℝ) 1 => OMA.S_mo_481899.reluRidge (t i) x.1)
          = fun i => M i := by
        rw [hM]
        rfl
      rw [hcomp]
      apply Matrix.linearIndependent_rows_of_det_ne_zero
      have hUT : M.IsUpperTriangular := by
        intro i j hji
        rw [hM, Matrix.of_apply]
        apply hzero
        have hji0 : (j : ℕ) < (i : ℕ) := hji
        have hji' : ((j : ℕ) : ℝ) + 1 ≤ ((i : ℕ) : ℝ) := by exact_mod_cast hji0
        simp only [ht]
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        have := mul_le_mul_of_nonneg_left hji' hs0.le
        linarith
      rw [Matrix.det_of_isUpperTriangular hUT]
      refine Finset.prod_ne_zero_iff.mpr (fun i _ => ?_)
      have hlt : s / (((i : ℕ) : ℝ) + 2) < t i := by
        simp only [ht]
        rw [div_lt_div_iff₀ (by positivity) (by positivity)]
        linarith
      rw [hM, Matrix.of_apply, hval _ _ hlt.le]
      exact (sub_pos.mpr hlt).ne'
    · intro w hw hcon
      have hn0 : 0 < n := hn
      have h0 := hcon ⟨0, hn0⟩
      have hti0 : t ⟨0, hn0⟩ = s := by rw [ht]; norm_num
      rw [hti0, hval s 0 hs0.le] at h0
      have hw2 : MeasureTheory.Integrable (fun x => w x ^ 2)
          (MeasureTheory.volume.restrict (Set.Icc (0 : ℝ) 1)) := (hw.pow 2).integrableOn_Icc
      have hpw : MeasureTheory.Integrable (fun x => OMA.S_mo_481899.reluRidge s x * w x)
          (MeasureTheory.volume.restrict (Set.Icc (0 : ℝ) 1)) := ((hc s).mul hw).integrableOn_Icc
      have hp2 : MeasureTheory.Integrable (fun x => OMA.S_mo_481899.reluRidge s x ^ 2)
          (MeasureTheory.volume.restrict (Set.Icc (0 : ℝ) 1)) := ((hc s).pow 2).integrableOn_Icc
      obtain ⟨l, hl⟩ : ∃ l : ℝ, l = 3 / s ^ 2 := ⟨_, rfl⟩
      have hnonneg : 0 ≤ ∫ x in Set.Icc (0 : ℝ) 1, (w x - l * OMA.S_mo_481899.reluRidge s x) ^ 2 :=
        MeasureTheory.integral_nonneg (fun x => sq_nonneg _)
      have e : ∀ x, (w x - l * OMA.S_mo_481899.reluRidge s x) ^ 2
          = (w x ^ 2 - (2 * l) * (OMA.S_mo_481899.reluRidge s x * w x))
            + l ^ 2 * OMA.S_mo_481899.reluRidge s x ^ 2 := by
        intro x
        ring
      simp_rw [e] at hnonneg
      have i1 : MeasureTheory.Integrable
          (fun x => w x ^ 2 - (2 * l) * (OMA.S_mo_481899.reluRidge s x * w x))
          (MeasureTheory.volume.restrict (Set.Icc (0 : ℝ) 1)) := hw2.sub (hpw.const_mul _)
      have i2 : MeasureTheory.Integrable (fun x => l ^ 2 * OMA.S_mo_481899.reluRidge s x ^ 2)
          (MeasureTheory.volume.restrict (Set.Icc (0 : ℝ) 1)) := hp2.const_mul _
      have i3 : MeasureTheory.Integrable
          (fun x => (2 * l) * (OMA.S_mo_481899.reluRidge s x * w x))
          (MeasureTheory.volume.restrict (Set.Icc (0 : ℝ) 1)) := hpw.const_mul _
      rw [MeasureTheory.integral_add i1 i2,
        MeasureTheory.integral_sub hw2 i3, MeasureTheory.integral_const_mul,
        MeasureTheory.integral_const_mul, h0, hint s hs0 (by linarith)] at hnonneg
      have key : 2 * l * (s - 0) - l ^ 2 * (s ^ 3 / 3) = 3 * s⁻¹ := by
        rw [hl]
        linear_combination (-3 * s⁻¹ * ((s * s⁻¹) ^ 2 + s * s⁻¹ - 1)) * (mul_inv_cancel₀ hs0.ne')
      have hCn' : C * n ≤ |C| * n := mul_le_mul_of_nonneg_right (le_abs_self C) (Nat.cast_nonneg n)
      rw [hsi] at key
      linarith
