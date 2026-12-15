import OMAStatements.S_mo_322657
import Mathlib

/-!
Minkowski supplies representatives. Round the coordinates of a generator's
logarithms in the given unit basis and cancel the integral part by a unit.
The product formula controls the omitted place. Test equality by multiplying
both classes by a small representative of the inverse.
-/

open scoped nonZeroDivisors NumberField Classical in
open OMA.S_mo_322657 NumberField NumberField.InfinitePlace NumberField.Units
  NumberField.Units.dirichletUnitTheorem in
theorem OMA.solution : type_of% @OMA.S_mo_322657.main := by
  intro n hn H
  have solve (K : Type) [Field K] [NumberField K] :
      Finite (SmallIdeal K) ∧
      (∃ b : LogBasis K, IsUnitBasis b) ∧
      Function.Surjective (fun I : SmallIdeal K => ClassGroup.mk0 I.1) ∧
      ∀ (b : LogBasis K), IsUnitBasis b → ∀ (R : ℕ), generatorBound b < (R : ℝ) →
        Finite (IntegerBox K R) ∧
        (∀ I : (Ideal (𝓞 K))⁰, Ideal.absNorm I.1 ≤ idealBound K ^ 3 →
          (FoundGenerator R I.1 ↔ Submodule.IsPrincipal I.1)) ∧
        ∀ I J T : SmallIdeal K,
          Entry R I J T ↔ ClassGroup.mk0 I.1 * ClassGroup.mk0 J.1 = ClassGroup.mk0 T.1 := by
    have sur : Function.Surjective (fun I : SmallIdeal K => ClassGroup.mk0 I.1) := by
      intro c
      obtain ⟨I, hi, h⟩ := exists_ideal_in_class_of_norm_le c
      refine ⟨⟨I, le_trans ?_ (le_max_right _ _)⟩, hi⟩
      exact Nat.cast_le (α := ℝ) |>.mp (h.trans (Nat.le_ceil _))
    refine ⟨Ideal.finite_setOfPred_absNorm_le₀ _, ?_, sur, ?_⟩
    · exact ⟨basisOfIsMaxRank (isMaxRank_fundSystem K), fun i =>
        ⟨fundSystem K i, (basisOfIsMaxRank_apply _ i).symm⟩⟩
    intro b hb R hR
    have one : 1 ≤ idealBound K := le_max_left _ _
    have gen (I : (Ideal (𝓞 K))⁰) (hi : Ideal.absNorm I.1 ≤ idealBound K ^ 3) :
        FoundGenerator R I.1 ↔ Submodule.IsPrincipal I.1 := by
      constructor
      · rintro ⟨x, hx⟩
        exact ⟨x.1, hx.symm⟩
      rintro ⟨x, hx⟩
      change I.val = Ideal.span {x} at hx
      have xn : x ≠ 0 := by
        intro e
        apply nonZeroDivisors.ne_zero I.property
        rw [hx, e, Ideal.span_singleton_eq_bot.mpr rfl]
        rfl
      let v : logSpace K := fun w => w.val.mult * Real.log (w.val (x : K))
      choose u hu using hb
      let z := fun i => ⌊b.repr v i⌋
      let a : Additive ((𝓞 K)ˣ) := -(∑ i, z i • Additive.ofMul (u i))
      let y : 𝓞 K := (a.toMul : 𝓞 K) * x
      have yn : (y : K) ≠ 0 := RingOfIntegers.coe_ne_zero_iff.mpr
        (show y ≠ 0 from mul_ne_zero a.toMul.ne_zero xn)
      have hy : Ideal.span {y} = I.val := by
        rw [hx, show y = _ * x from rfl, ← Ideal.span_singleton_mul_span_singleton,
          Ideal.span_singleton_eq_top.mpr a.toMul.isUnit, Ideal.top_mul]
      let f := fun w : InfinitePlace K => (w.mult : ℝ) * Real.log (w (y : K))
      let S := ∑ i, ‖b i‖
      have hs : 0 ≤ S := Finset.sum_nonneg fun _ _ => norm_nonneg _
      have approx : ‖v + logEmbedding K a‖ ≤ S := by
        have eq : v + logEmbedding K a = ∑ i, Int.fract (b.repr v i) • b i := by
          simp only [a, map_neg, map_sum, map_zsmul, hu, Int.fract, sub_smul,
            Finset.sum_sub_distrib, b.sum_repr, Int.cast_smul_eq_zsmul, z]
          rw [sub_eq_add_neg]
        rw [eq]
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (Int.fract_nonneg _)]
        exact mul_le_of_le_one_left (norm_nonneg _) (Int.fract_lt_one _).le
      have small (w : InfinitePlace K) (hw : w ≠ w₀) : |f w| ≤ S := by
        have h := (norm_le_pi_norm (v + logEmbedding K a) ⟨w, hw⟩).trans approx
        change ‖(w.mult : ℝ) * Real.log (w (x : K)) +
          w.mult * Real.log (w (a.toMul : K))‖ ≤ S at h
        rw [Real.norm_eq_abs, add_comm, ← mul_add] at h
        change |(w.mult : ℝ) * Real.log (w ((a.toMul : K) * (x : K)))| ≤ S
        rw [map_mul, Real.log_mul (pos_at_place a.toMul w).ne'
          (InfinitePlace.pos_iff.mpr (RingOfIntegers.coe_ne_zero_iff.mpr xn)).ne']
        exact h
      let B := (idealBound K : ℝ) ^ 3
      have bp : 1 ≤ B := one_le_pow₀ (by exact_mod_cast one)
      have total : ∑ w, f w ≤ Real.log B := by
        have prod : ∏ w : InfinitePlace K, w (y : K) ^ w.mult =
            (Ideal.absNorm I.val : ℝ) := by
          rw [prod_eq_abs_norm, ← Algebra.coe_norm_int, ← hy, Ideal.absNorm_span_singleton,
            Rat.cast_abs, Rat.cast_intCast, Nat.cast_natAbs, Int.cast_abs]
        have nz (w : InfinitePlace K) (_ : w ∈ Finset.univ) :
            w (y : K) ^ w.mult ≠ 0 := pow_ne_zero _ (InfinitePlace.pos_iff.mpr yn).ne'
        have e := congrArg Real.log prod
        rw [Real.log_prod nz] at e
        simp only [Real.log_pow] at e
        refine e.le.trans (Real.log_le_log ?_ ?_)
        · exact Nat.cast_pos.mpr (Nat.pos_of_ne_zero (Ideal.absNorm_ne_zero_of_nonZeroDivisors I))
        · unfold B
          exact_mod_cast hi
      refine ⟨⟨y, ?_⟩, hy⟩
      intro w
      let N := (Nat.card (InfinitePlace K) : ℝ)
      have cn : 1 ≤ N := by
        unfold N
        rw [Nat.card_eq_fintype_card]
        exact_mod_cast (show 1 ≤ Fintype.card (InfinitePlace K) from Fintype.card_pos)
      have bound : f w ≤ Real.log B + N * S := by
        by_cases hw : w = w₀
        · rw [Fintype.sum_eq_add_sum_subtype_ne f w] at total
          have low : -(N * S) ≤ ∑ j : {j : InfinitePlace K // j ≠ w}, f j := by
            calc
              _ ≤ -(↑(Fintype.card {j : InfinitePlace K // j ≠ w}) * S) := by
                apply neg_le_neg
                apply mul_le_mul_of_nonneg_right _ hs
                unfold N
                rw [Nat.card_eq_fintype_card]
                exact Nat.cast_le.mpr (Fintype.card_le_of_injective Subtype.val Subtype.val_injective)
              _ = ∑ _j : {j : InfinitePlace K // j ≠ w}, -S := by simp
              _ ≤ _ := Finset.sum_le_sum fun j _ =>
                (abs_le.mp (small j (by rw [← hw]; exact j.property))).1
          linarith
        · exact (le_abs_self _).trans ((small w hw).trans
            (le_add_of_nonneg_of_le (Real.log_nonneg bp) (le_mul_of_one_le_left hs cn)))
      apply le_trans _ hR.le
      change w (y : K) ≤ Real.exp (Real.log B + N * S)
      rw [← Real.log_le_iff_le_exp (InfinitePlace.pos_iff.mpr yn)]
      rcases le_total (Real.log (w (y : K))) 0 with h | h
      · exact h.trans (add_nonneg (Real.log_nonneg bp) (mul_nonneg (zero_le_one.trans cn) hs))
      exact (le_mul_of_one_le_left h one_le_mult).trans bound
    refine ⟨?_, gen, ?_⟩
    · let F := {x : K | IsIntegral ℤ x ∧ ∀ φ : K →+* ℂ, ‖φ x‖ ≤ (R : ℝ)}
      have : Finite F := Embeddings.finite_of_norm_le K ℂ R
      exact Finite.of_injective (fun x : IntegerBox K R =>
        (⟨x.1, x.1.property, (le_iff_le _ _).mp x.2⟩ : F))
        (fun _ _ h => Subtype.ext (RingOfIntegers.ext_iff.mpr (congrArg (fun t : F => t.val) h)))
    intro I J T
    have test (U : (Ideal (𝓞 K))⁰) (h : Ideal.absNorm U.val ≤ idealBound K ^ 3) :
        FoundGenerator R U.val ↔ ClassGroup.mk0 U = 1 :=
      (gen U h).trans (ClassGroup.mk0_eq_one_iff U.property).symm
    have pair (L : SmallIdeal K) : FoundGenerator R (T.1.1 * L.1.1) ↔
        ClassGroup.mk0 T.1 * ClassGroup.mk0 L.1 = 1 := by
      rw [← map_mul]
      apply test (T.1 * L.1)
      change Ideal.absNorm (T.1.1 * L.1.1) ≤ _
      rw [map_mul, pow_succ, sq]
      exact Nat.mul_le_mul (T.2.trans (Nat.le_mul_of_pos_right _ one)) L.2
    have triple (L : SmallIdeal K) : FoundGenerator R (I.1.1 * J.1.1 * L.1.1) ↔
        ClassGroup.mk0 I.1 * ClassGroup.mk0 J.1 * ClassGroup.mk0 L.1 = 1 := by
      rw [← map_mul, ← map_mul]
      apply test (I.1 * J.1 * L.1)
      change Ideal.absNorm (I.1.1 * J.1.1 * L.1.1) ≤ _
      rw [map_mul, map_mul, pow_succ, sq]
      exact Nat.mul_le_mul (Nat.mul_le_mul I.2 J.2) L.2
    constructor
    · rintro ⟨L, h, k⟩
      exact mul_right_cancel (((triple L).mp h).trans ((pair L).mp k).symm)
    intro e
    obtain ⟨L, hl⟩ := sur (ClassGroup.mk0 T.1)⁻¹
    change ClassGroup.mk0 L.1 = _ at hl
    exact ⟨L, (triple L).mpr (by rw [e, hl, mul_inv_cancel]),
      (pair L).mpr (by rw [hl, mul_inv_cancel])⟩
  exact solve (FieldOf n H)
