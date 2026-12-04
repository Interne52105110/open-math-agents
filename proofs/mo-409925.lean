import OMAStatements.S_mo_409925
import Mathlib

/-!
Map everything to `k[[X]]` with `PowerSeries.map q`, which kills `C π` and fixes `X`.
(1) `X ^ n ∈ I ^ n`; if it were in `P = (C π)` its image `X ^ n` would vanish in `k[[X]]`.
(2) The class of `X` squares to zero in the quotient; it is nonzero because `P ⊔ I ^ 2` maps
into `(X ^ 2)` in `k[[X]]`, while `X ∉ (X ^ 2)` (look at coefficient 1).
-/

theorem OMA.solution : type_of% @OMA.S_mo_409925.main := by
  intro R k _ _ q π hπ P I
  let φ : PowerSeries R →+* PowerSeries k := PowerSeries.map q
  have hφC : φ (PowerSeries.C π) = 0 := by
    simp only [φ, PowerSeries.map_C, hπ, map_zero]
  have hφX : φ PowerSeries.X = PowerSeries.X := PowerSeries.map_X q
  have hXI : (PowerSeries.X : PowerSeries R) ∈ I := Ideal.subset_span (by simp)
  refine ⟨?_, ?_⟩
  · intro n h
    have hmem : (PowerSeries.X : PowerSeries R) ^ n ∈ P := h (Ideal.pow_mem_pow hXI n)
    obtain ⟨a, ha⟩ := Ideal.mem_span_singleton'.mp hmem
    have h2 := congrArg φ ha
    rw [map_mul, hφC, mul_zero, map_pow, hφX] at h2
    exact pow_ne_zero n PowerSeries.X_ne_zero h2.symm
  · intro hred
    let J : Ideal (PowerSeries R) :=
      Ideal.comap φ (Ideal.span {(PowerSeries.X : PowerSeries k) ^ 2})
    have hP : P ≤ J := by
      refine Ideal.span_le.mpr (Set.singleton_subset_iff.mpr ?_)
      change φ (PowerSeries.C π) ∈ Ideal.span {(PowerSeries.X : PowerSeries k) ^ 2}
      rw [hφC]
      exact Ideal.zero_mem _
    have hI : I ≤ Ideal.comap φ (Ideal.span {(PowerSeries.X : PowerSeries k)}) := by
      refine Ideal.span_le.mpr ?_
      intro x hx
      rcases hx with rfl | hx
      · change φ (PowerSeries.C π) ∈ Ideal.span {(PowerSeries.X : PowerSeries k)}
        rw [hφC]
        exact Ideal.zero_mem _
      · rw [Set.mem_singleton_iff] at hx
        subst hx
        change φ PowerSeries.X ∈ Ideal.span {(PowerSeries.X : PowerSeries k)}
        rw [hφX]
        exact Ideal.mem_span_singleton_self _
    have hI2 : I ^ 2 ≤ J := by
      refine (Ideal.pow_right_mono hI 2).trans ((Ideal.le_comap_pow _ 2).trans ?_)
      rw [Ideal.span_singleton_pow]
    have hle : P ⊔ I ^ 2 ≤ J := sup_le hP hI2
    have hY : IsNilpotent (Ideal.Quotient.mk (P ⊔ I ^ 2) PowerSeries.X) := by
      refine ⟨2, ?_⟩
      rw [← map_pow, Ideal.Quotient.eq_zero_iff_mem]
      exact le_sup_right (a := P) (Ideal.pow_mem_pow hXI 2)
    have h0 := IsReduced.eq_zero _ hY
    rw [Ideal.Quotient.eq_zero_iff_mem] at h0
    have h1 : φ PowerSeries.X ∈ Ideal.span {(PowerSeries.X : PowerSeries k) ^ 2} := hle h0
    rw [hφX] at h1
    obtain ⟨b, hb⟩ := Ideal.mem_span_singleton'.mp h1
    have h3 := congrArg (PowerSeries.coeff 1) hb
    rw [PowerSeries.coeff_mul_X_pow', PowerSeries.coeff_one_X, if_neg (by norm_num)] at h3
    exact zero_ne_one h3
