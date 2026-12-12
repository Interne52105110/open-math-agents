import OMAStatements.S_mo_83841
import Mathlib

/-!
Everything is checked coefficientwise. A nilpotent `2 × 2` complex matrix satisfies `A * A = 0`
(its characteristic polynomial is `X ^ 2`). Then the loop `I + t⁻¹ A` has inverse `I - t⁻¹ A`,
the graph lattice is described by its coefficients in degrees `≤ -2`, and the ambient terms
`t^(-k-1) A (t + A)^k x` all equal `t⁻¹ A x`, so their `t⁻¹` coefficients form a constant
sequence, which is not summable when nonzero.
-/

open OMA.S_mo_83841 in
theorem OMA.solution : type_of% @OMA.S_mo_83841.main := by
  have extW : ∀ x y : W, (∀ n, coeffVec x n = coeffVec y n) → x = y := fun x y h =>
    funext fun i => HahnSeries.ext (funext fun n => congrFun (h n) i)
  have cAdd : ∀ (x y : W) n, coeffVec (x + y) n = coeffVec x n + coeffVec y n :=
    fun _ _ _ => funext fun _ => HahnSeries.coeff_add
  have cSub : ∀ (x y : W) n, coeffVec (x - y) n = coeffVec x n - coeffVec y n :=
    fun _ _ _ => funext fun _ => HahnSeries.coeff_sub
  have cMonoS : ∀ k (u : V), coeffVec (monomial k u) k = u := fun k u =>
    funext fun i => HahnSeries.coeff_single_same k (u i)
  have cMonoN : ∀ k n (u : V), n ≠ k → coeffVec (monomial k u) n = 0 := fun _ _ _ h =>
    funext fun _ => HahnSeries.coeff_single_of_ne h
  have cShift : ∀ k n (x : W), coeffVec (shift k x) n = coeffVec x (n - k) := by
    intro k n x
    funext i
    have h := HahnSeries.coeff_single_mul_add (r := (1 : ℂ)) (x := x i) (a := n - k) (b := k)
    rw [sub_add_cancel, one_mul] at h
    exact h
  have cAct : ∀ (A : Mat) (x : W) n, coeffVec (act A x) n = A.mulVec (coeffVec x n) := by
    intro A x n
    funext i
    simp only [coeffVec, act, Matrix.mulVec, dotProduct, Matrix.map_apply,
      HahnSeries.coeff_sum, HahnSeries.C_mul_eq_smul, HahnSeries.coeff_smul, smul_eq_mul]
  have cLoop : ∀ (A : Mat) (x : W) n,
      coeffVec (loop A x) n = coeffVec x n + A.mulVec (coeffVec x (n - -1)) := by
    intro A x n
    rw [loop, cAdd, cShift, cAct]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · ext x
    constructor
    · intro hx
      have hx' : ∀ n : ℤ, n < 0 → coeffVec x n = 0 := hx
      refine ⟨fun i => PowerSeries.mk fun k => (x i).coeff k, ?_⟩
      funext i
      refine HahnSeries.ext (funext fun n => ?_)
      show ((PowerSeries.mk fun k : ℕ => (x i).coeff k : PowerSeries ℂ) : K).coeff n =
        (x i).coeff n
      rw [PowerSeries.coeff_coe]
      split_ifs with h
      · exact (congrFun (hx' n h) i).symm
      · rw [PowerSeries.coeff_mk, Int.natAbs_of_nonneg (not_lt.1 h)]
    · rintro ⟨y, rfl⟩
      show ∀ n : ℤ, n < 0 → coeffVec (fun i => (y i : K)) n = 0
      intro n hn
      funext i
      show ((y i : K)).coeff n = 0
      rw [PowerSeries.coeff_coe, if_pos hn]
  · ext x
    constructor
    · intro hx
      have hx' : ∀ n : ℤ, n < -1 → coeffVec x n = 0 := hx
      refine ⟨fun i => PowerSeries.mk fun k => (x i).coeff ((k : ℤ) - 1), ?_⟩
      refine extW _ _ fun n => ?_
      beta_reduce
      rw [cShift]
      funext i
      show ((PowerSeries.mk fun k : ℕ => (x i).coeff ((k : ℤ) - 1) : PowerSeries ℂ) : K).coeff
        (n - -1) = (x i).coeff n
      rw [PowerSeries.coeff_coe]
      split_ifs with h
      · exact (congrFun (hx' n (by omega)) i).symm
      · rw [PowerSeries.coeff_mk, Int.natAbs_of_nonneg (not_lt.1 h), sub_neg_eq_add,
          add_sub_cancel_right]
    · rintro ⟨y, rfl⟩
      show ∀ n : ℤ, n < -1 → coeffVec (shift (-1) fun i => (y i : K)) n = 0
      intro n hn
      rw [cShift]
      funext i
      show ((y i : K)).coeff (n - -1) = 0
      rw [PowerSeries.coeff_coe, if_pos (by omega)]
  · intro x hx u
    have hx' : ∀ n : ℤ, n < -1 → coeffVec x n = 0 := hx
    show (∀ n : ℤ, n < 0 → coeffVec (x - monomial (-1) u) n = 0) ↔ _
    constructor
    · intro h
      have h1 := h (-1) (by norm_num)
      rw [cSub, cMonoS, sub_eq_zero] at h1
      exact h1
    · intro h n hn
      rw [cSub]
      rcases lt_or_eq_of_le (show n ≤ -1 by omega) with h1 | h1
      · rw [hx' n h1, cMonoN (-1) n u (by omega), sub_zero]
      · rw [h1, cMonoS, h, sub_self]
  · intro u
    refine ⟨?_, cMonoS _ _⟩
    show ∀ n : ℤ, n < -1 → coeffVec (monomial (-1) u) n = 0
    intro n hn
    exact cMonoN (-1) n u (by omega)
  · intro x hx
    have hx' : ∀ n : ℤ, n < -1 → coeffVec x n = 0 := hx
    show ∀ n : ℤ, n < 0 → coeffVec (shift 1 x) n = 0
    intro n hn
    rw [cShift]
    exact hx' _ (by omega)
  · intro u
    rw [quotientT, cShift]
    exact cMonoN (-1) (-1 - 1) u (by norm_num)
  · intro A hA
    have hA2 : A * A = 0 := by
      have h1 := (Matrix.isNilpotent_charpoly_sub_pow_of_isNilpotent hA).eq_zero
      rw [sub_eq_zero] at h1
      have h2 := Matrix.aeval_self_charpoly A
      rw [h1, Fintype.card_fin, map_pow, Polynomial.aeval_X, sq] at h2
      exact h2
    have hAA : ∀ u : V, A.mulVec (A.mulVec u) = 0 := fun u => by
      rw [Matrix.mulVec_mulVec, hA2, Matrix.zero_mulVec]
    have hchar : ∀ x, x ∈ graphLattice A ↔ (∀ n : ℤ, n < -2 → coeffVec x n = 0) ∧
        coeffVec x (-2) = A.mulVec (coeffVec x (-1)) := by
      intro x
      constructor
      · rintro ⟨u, w, hw, rfl⟩
        have hw' : ∀ n : ℤ, n < 0 → coeffVec w n = 0 := hw
        refine ⟨fun n hn => ?_, ?_⟩
        · simp only [cAdd, hw' n (by omega), cMonoN (-1) n u (by omega),
            cMonoN (-2) n _ (by omega), add_zero]
        · simp only [cAdd, hw' (-2) (by norm_num), hw' (-1) (by norm_num), cMonoS,
            cMonoN (-1) (-2) u (by norm_num), cMonoN (-2) (-1) _ (by norm_num), zero_add, add_zero]
      · rintro ⟨h1, h2⟩
        refine ⟨coeffVec x (-1), x - monomial (-1) (coeffVec x (-1)) -
          monomial (-2) (A.mulVec (coeffVec x (-1))), ?_, by abel⟩
        show ∀ n : ℤ, n < 0 → coeffVec (x - monomial (-1) (coeffVec x (-1)) -
          monomial (-2) (A.mulVec (coeffVec x (-1)))) n = 0
        intro n hn
        simp only [cSub]
        rcases (by omega : n < -2 ∨ n = -2 ∨ n = -1) with h | h | h
        · rw [h1 n h, cMonoN (-1) n _ (by omega), cMonoN (-2) n _ (by omega), sub_zero, sub_zero]
        · rw [h, h2, cMonoS, cMonoN (-1) (-2) _ (by norm_num), sub_zero, sub_self]
        · rw [h, cMonoS, cMonoN (-2) (-1) _ (by norm_num), sub_self, sub_zero]
    have hbase : ∀ x, x ∈ baseLattice ↔ ∀ n : ℤ, n < -1 → coeffVec x n = 0 := fun _ => Iff.rfl
    have hinv : ∀ x, loop (-A) (loop A x) = x ∧ loop A (loop (-A) x) = x := by
      intro x
      constructor
      · refine extW _ _ fun n => ?_
        simp only [cLoop, Matrix.neg_mulVec, Matrix.mulVec_add, hAA]
        abel
      · refine extW _ _ fun n => ?_
        simp only [cLoop, Matrix.neg_mulVec, Matrix.mulVec_neg, Matrix.mulVec_add, hAA,
          neg_zero, add_zero]
        abel
    have hgraph : graphLattice A = loop A '' baseLattice := by
      ext y
      rw [hchar]
      constructor
      · rintro ⟨h1, h2⟩
        refine ⟨loop (-A) y, (hbase _).2 fun n hn => ?_, (hinv y).2⟩
        rw [cLoop, Matrix.neg_mulVec]
        rcases (by omega : n < -3 ∨ n = -3 ∨ n = -2) with h | h | h
        · rw [h1 n (by omega), h1 (n - -1) (by omega), Matrix.mulVec_zero, neg_zero, add_zero]
        · rw [h, h1 (-3) (by norm_num), show (-3 : ℤ) - -1 = -2 by norm_num, h2, hAA, neg_zero,
            add_zero]
        · rw [h, show (-2 : ℤ) - -1 = -1 by norm_num, h2, add_neg_cancel]
      · rintro ⟨z, hz, rfl⟩
        have hz' := (hbase z).1 hz
        refine ⟨fun n hn => ?_, ?_⟩
        · rw [cLoop, hz' n (by omega), hz' (n - -1) (by omega), Matrix.mulVec_zero, add_zero]
        · rw [cLoop, cLoop, hz' (-2) (by norm_num), zero_add,
            show (-2 : ℤ) - -1 = -1 by norm_num, Matrix.mulVec_add, hAA, add_zero]
    have hpow : ∀ (x : W) (k : ℕ) n,
        coeffVec (act A (ambientPower A x k)) n = A.mulVec (coeffVec x (n - k)) := by
      intro x k
      induction k with
      | zero => intro n; rw [cAct]; simp [ambientPower]
      | succ k ih =>
        intro n
        rw [ambientPower, cAct, cAdd, cShift, cAct, Matrix.mulVec_add, hAA, add_zero,
          ← cAct A (ambientPower A x k) (n - 1), ih (n - 1),
          show n - 1 - (k : ℤ) = n - ((k + 1 : ℕ) : ℤ) by push_cast; ring]
    have hamb : ∀ (k : ℕ) (x : W), ambientTerm A k x = shift (-1) (act A x) := by
      intro k x
      refine extW _ _ fun n => ?_
      rw [ambientTerm, cShift, cShift, hpow, cAct,
        show n - (-(k : ℤ) - 1) - k = n - -1 by ring]
    refine ⟨hgraph, ?_, hinv, hchar, ?_, ?_, hamb, ?_⟩
    · intro x
      rw [Matrix.add_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec, loop]
      rfl
    · intro x hx
      obtain ⟨h1, h2⟩ := (hchar x).1 hx
      have e2 : coeffVec (shift 1 x) (-1) = A.mulVec (coeffVec x (-1)) := by
        rw [cShift, show (-1 : ℤ) - 1 = -2 by norm_num, h2]
      refine ⟨(hchar _).2 ⟨fun n hn => ?_, ?_⟩, e2⟩
      · rw [cShift]
        exact h1 _ (by omega)
      · rw [e2, hAA, cShift, show (-2 : ℤ) - 1 = -3 by norm_num]
        exact h1 _ (by norm_num)
    · intro u
      constructor
      · simp [graphTerm]
      · intro k
        unfold graphTerm
        rw [pow_succ', ← mul_assoc, hA2, zero_mul, Matrix.zero_mulVec]
        funext i
        exact HahnSeries.single_eq_zero
    · intro u i hne hs
      have hconst : (fun k : ℕ => (ambientTerm A k (monomial 0 u) i).coeff (-1)) =
          fun _ => A.mulVec u i := by
        funext k
        show coeffVec (ambientTerm A k (monomial 0 u)) (-1) i = _
        rw [hamb, cShift, cAct, show (-1 : ℤ) - -1 = 0 by norm_num, cMonoS]
      rw [hconst] at hs
      exact hne (tendsto_nhds_unique tendsto_const_nhds hs.tendsto_atTop_zero)
