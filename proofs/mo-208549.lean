import OMAStatements.S_mo_208549
import Mathlib

/-!
The normalized trace averages the orbit. An ultrametric bounds this average
by the largest error and forces every automorphism fixing the approximant
in Krasner's criterion to fix the point. Scale the square root of two by
a prime product power divided by a large integer congruent to one.
-/

theorem OMA.solution : type_of% @OMA.S_mo_208549.main := by
  classical
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro K L _ _ _ _ _ _ n p
    let _ : CharZero L := charZero_of_injective_algebraMap (algebraMap K L).injective
    let d := Module.finrank K L
    have hd : 0 < d := Module.finrank_pos
    have hc : Fintype.card (L ≃ₐ[K] L) = d := by
      rw [← Nat.card_eq_fintype_card]
      exact IsGalois.card_aut_eq_finrank K L
    let q := fun j => Algebra.trace K L (p j) / (d : K)
    have err (v : AbsoluteValue L ℝ) (j : Fin n) :
        v (p j - algebraMap K L (q j)) =
        v (∑ σ : L ≃ₐ[K] L, (σ (p j) - p j)) / v (d : L) := by
      rw [v.map_sub, ← map_div₀]
      apply congrArg v
      dsimp only [q]
      rw [map_div₀, map_natCast, trace_eq_sum_automorphisms,
        Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, hc, nsmul_eq_mul,
        sub_div, mul_div_cancel_left₀ _ (show (d : L) ≠ 0 from Nat.cast_ne_zero.mpr hd.ne')]
    have orbit (v : AbsoluteValue L ℝ) (inv : ∀ (σ : L ≃ₐ[K] L) x, v (σ x) = v x)
        (σ : L ≃ₐ[K] L) (j : Fin n) (r : K) :
        v (σ (p j) - algebraMap K L r) = v (p j - algebraMap K L r) := by
      simpa only [map_sub, AlgEquiv.commutes] using inv σ (p j - algebraMap K L r)
    refine ⟨q, ?_, ?_, ?_⟩
    · intro v ε hv h j
      rw [err, show v (d : L) = (d : ℝ) from hv, div_le_iff₀ (by positivity)]
      have bound (s : Finset (L ≃ₐ[K] L)) :
          v (∑ σ ∈ s, (σ (p j) - p j)) ≤ ε * s.card := by
        induction s using Finset.induction_on with
        | empty => simp
        | @insert a s ha ih =>
          rw [Finset.sum_insert ha, Finset.card_insert_of_notMem ha, Nat.cast_add, Nat.cast_one]
          apply (v.add_le _ _).trans
          linarith [h a j]
      simpa only [Finset.card_univ, hc] using bound Finset.univ
    · intro v hu hv
      have bound (j : Fin n) (ε : ℝ) (he : 0 ≤ ε)
          (h : ∀ σ : L ≃ₐ[K] L, v (σ (p j) - p j) ≤ ε) :
          v (p j - algebraMap K L (q j)) ≤ ε := by
        rw [err, show v (d : L) = 1 from hv, div_one]
        suffices ∀ s : Finset (L ≃ₐ[K] L), v (∑ σ ∈ s, (σ (p j) - p j)) ≤ ε from this _
        intro s
        induction s using Finset.induction_on with
        | empty => simpa using he
        | @insert a s ha ih =>
          rw [Finset.sum_insert ha]
          exact (hu _ _).trans (max_le (h a) ih)
      refine ⟨fun ε he h j => bound j ε he (fun σ => h σ j), ?_⟩
      intro inv r j
      apply bound j _ (v.nonneg _)
      intro σ
      rw [← sub_add_sub_cancel (σ (p j)) (algebraMap K L (r j)) (p j)]
      exact (hu _ _).trans (max_le (orbit v inv σ j (r j)).le (v.map_sub _ _).le)
    · intro v r ε inv h
      constructor
      · intro σ j
        rw [← sub_add_sub_cancel (σ (p j)) (algebraMap K L (r j)) (p j), two_mul]
        exact (v.add_le _ _).trans (add_le_add ((orbit v inv σ j _).le.trans (h j))
          ((v.map_sub _ _).le.trans (h j)))
      · intro hu σ j
        rw [← sub_add_sub_cancel (σ (p j)) (algebraMap K L (r j)) (p j)]
        exact (hu _ _).trans (max_le ((orbit v inv σ j _).le.trans (h j))
          ((v.map_sub _ _).le.trans (h j)))
  · intro K L _ _ _ _ _ v hu inv x y h
    let E := IntermediateField.adjoin K ({y} : Set L)
    change x ∈ E
    rw [← IsGalois.fixedField_fixingSubgroup E, IntermediateField.mem_fixedField_iff]
    intro σ hs
    have hy : σ y = y := (IntermediateField.mem_fixingSubgroup_iff E σ).mp hs y
      (IntermediateField.subset_adjoin K _ (Set.mem_singleton y))
    have he := inv σ (y - x)
    rw [map_sub, hy, v.map_sub] at he
    by_contra hn
    apply (h σ hn).not_ge
    rw [← sub_add_sub_cancel (σ x) y x]
    exact (hu _ _).trans (max_le he.le le_rfl)
  · intro K L _ _ _ _ _ v x
    rw [IsGalois.mem_range_algebraMap_iff_fixed]
    constructor
    · intro h ε he σ
      rw [h σ, sub_self, map_zero]
      exact he
    · intro h σ
      by_contra hn
      have hp := lt_of_le_of_ne (v.nonneg (σ x - x)) (Ne.symm (mt (v.map_sub_eq_zero_iff _ _).mp hn))
      exact (lt_irrefl _) (h _ hp σ)
  · intro S hS N ε he
    let P := ∏ q ∈ S, q
    have hp : 0 < P := Finset.prod_pos fun q hq => (hS q hq).pos
    obtain ⟨t, ht⟩ := exists_nat_gt (2 * Real.sqrt 2 * (P : ℝ) ^ N / ε)
    let b := P * t + 1
    have hb : 0 < b := Nat.succ_pos _
    have ht' : (t : ℝ) ≤ b := by
      exact_mod_cast (show t ≤ b from (Nat.le_mul_of_pos_left t hp).trans (Nat.le_succ _))
    let r : ℚ := (P : ℚ) ^ N / b
    have hr : 0 < r := by unfold r; positivity
    refine ⟨Real.sqrt 2 * (r : ℝ), 2 * r ^ 2, ?_, ?_, ?_, ?_⟩
    · rw [mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
      norm_num
    · exact fun a ha => (irrational_sqrt_two.mul_ratCast hr.ne') ⟨a, ha⟩
    · rw [sub_eq_add_neg, ← neg_add, abs_neg, ← two_mul, abs_of_pos (by positivity)]
      unfold r
      push_cast
      rw [← mul_assoc, ← mul_div_assoc, div_lt_iff₀ (show (0 : ℝ) < b by positivity), mul_comm ε]
      exact (div_lt_iff₀ he).mp (ht.trans_le ht')
    · intro q hq
      have hd : q ∣ P := Finset.dvd_prod_of_mem id hq
      refine ⟨8 * (P : ℤ) ^ (2 * N), (b : ℤ) ^ 2, by positivity, ?_, ?_, ?_⟩
      · unfold r
        push_cast
        rw [div_pow, mul_comm 2 N, pow_mul]
        ring
      · exact dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd (by exact_mod_cast hd) _) _
      · intro h
        have hq' : q ∣ b ^ 2 := by exact_mod_cast h
        have h1 := (hS q hq).dvd_of_dvd_pow hq'
        exact (hS q hq).not_dvd_one ((Nat.dvd_add_right (dvd_mul_of_dvd_left hd t)).mp h1)