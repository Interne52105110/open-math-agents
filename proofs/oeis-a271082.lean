import OMAStatements.S_oeis_a271082
import Mathlib

/-!
A closed form for the fold from an arbitrary state (p, e) is proved by induction on the list;
it gives the displayed formula. Along a trajectory that arrives at 1 the invariant
(numerator at 3) = denominator * (current value) is preserved, which gives the root 3.
The degree and the leading coefficient are read off the closed form (x > 1 is not zero, and
the other terms have smaller degree). The two examples are direct computations.
-/

open Polynomial in
theorem OMA.solution : type_of% @OMA.S_oeis_a271082.main := by
  have G : ∀ (ds : List ℕ) (p : ℤ[X]) (e : ℤ),
      ds.foldl (fun (s : ℤ[X] × ℤ) (d : ℕ) => (X * s.1 + C s.2, s.2 * (2 : ℤ) ^ d)) (p, e) =
      (p * X ^ ds.length + ∑ j ∈ Finset.range ds.length,
          C (e * (2 : ℤ) ^ (ds.take j).sum) * X ^ (ds.length - 1 - j),
        e * (2 : ℤ) ^ ds.sum) := by
    intro ds
    induction ds with
    | nil =>
      intro p e
      simp
    | cons d ds ih =>
      intro p e
      show List.foldl _ (X * p + C e, e * (2 : ℤ) ^ d) ds = _
      rw [ih, Prod.mk.injEq]
      refine ⟨?_, ?_⟩
      · have hS : ∑ j ∈ Finset.range ds.length,
            C (e * (2 : ℤ) ^ ((d :: ds).take (j + 1)).sum) *
              X ^ (ds.length + 1 - 1 - (j + 1)) =
            ∑ j ∈ Finset.range ds.length,
              C (e * (2 : ℤ) ^ d * (2 : ℤ) ^ (ds.take j).sum) * X ^ (ds.length - 1 - j) :=
          Finset.sum_congr rfl (fun j _ => by
            rw [List.take_succ_cons, List.sum_cons, pow_add, ← mul_assoc,
              show ds.length + 1 - 1 - (j + 1) = ds.length - 1 - j from by omega])
        have h0 : (C (e * (2 : ℤ) ^ ((d :: ds).take 0).sum) : ℤ[X]) *
            X ^ (ds.length + 1 - 1 - 0) = C e * X ^ ds.length := by
          simp
        rw [List.length_cons, Finset.sum_range_succ', hS, h0]
        ring
      · rw [List.sum_cons, pow_add, mul_assoc]
  have B : ∀ (ds : List ℕ) (x : ℕ) (p : ℤ[X]) (e : ℤ), OMA.S_oeis_a271082.Arrives x ds →
      p.eval 3 = e * (x : ℤ) →
      (ds.foldl (fun (s : ℤ[X] × ℤ) (d : ℕ) => (X * s.1 + C s.2, s.2 * (2 : ℤ) ^ d))
        (p, e)).1.eval 3 =
      (ds.foldl (fun (s : ℤ[X] × ℤ) (d : ℕ) => (X * s.1 + C s.2, s.2 * (2 : ℤ) ^ d))
        (p, e)).2 := by
    intro ds
    induction ds with
    | nil =>
      intro x p e hA hp
      have hx : x = 1 := hA
      subst hx
      simpa using hp
    | cons d ds ih =>
      intro x p e hA hp
      have hA2 : 1 < x ∧ Odd x ∧ 0 < d ∧ 2 ^ d ∣ 3 * x + 1 ∧ Odd ((3 * x + 1) / 2 ^ d) ∧
          OMA.S_oeis_a271082.Arrives ((3 * x + 1) / 2 ^ d) ds := hA
      obtain ⟨-, -, -, hdvd, -, hA'⟩ := hA2
      refine ih ((3 * x + 1) / 2 ^ d) (X * p + C e) (e * (2 : ℤ) ^ d) hA' ?_
      have hdiv : (3 * x + 1) / 2 ^ d * 2 ^ d = 3 * x + 1 := Nat.div_mul_cancel hdvd
      have hz : (((3 * x + 1) / 2 ^ d : ℕ) : ℤ) * (2 : ℤ) ^ d = 3 * (x : ℤ) + 1 := by
        exact_mod_cast hdiv
      rw [eval_add, eval_mul, eval_X, eval_C, hp]
      linear_combination (-e) * hz
  have P1 : ∀ (x : ℕ) (ds : List ℕ),
      OMA.S_oeis_a271082.rowPolynomial x ds =
        C (x : ℤ) * X ^ ds.length +
          (∑ j ∈ Finset.range ds.length,
            C ((2 : ℤ) ^ (ds.take j).sum) * X ^ (ds.length - 1 - j)) -
          C ((2 : ℤ) ^ ds.sum) := by
    intro x ds
    show (ds.foldl (fun (s : ℤ[X] × ℤ) (d : ℕ) => (X * s.1 + C s.2, s.2 * (2 : ℤ) ^ d))
        (C (x : ℤ), (1 : ℤ))).1 -
      C (ds.foldl (fun (s : ℤ[X] × ℤ) (d : ℕ) => (X * s.1 + C s.2, s.2 * (2 : ℤ) ^ d))
        (C (x : ℤ), (1 : ℤ))).2 = _
    rw [G]
    simp only [one_mul]
  refine ⟨P1, ?_, ?_, ?_⟩
  · intro x ds hne hA
    have hx1 : 1 < x := by
      cases ds with
      | nil => exact absurd rfl hne
      | cons d ds' =>
        exact (show 1 < x ∧ Odd x ∧ 0 < d ∧ 2 ^ d ∣ 3 * x + 1 ∧ Odd ((3 * x + 1) / 2 ^ d) ∧
          OMA.S_oeis_a271082.Arrives ((3 * x + 1) / 2 ^ d) ds' from hA).1
    have hx0 : (x : ℤ) ≠ 0 := by
      have h : (0 : ℤ) < (x : ℤ) := by exact_mod_cast (show 0 < x by omega)
      exact ne_of_gt h
    have hn : 0 < ds.length :=
      Nat.pos_of_ne_zero (fun h0 => hne (List.eq_nil_of_length_eq_zero h0))
    have hq : ((∑ j ∈ Finset.range ds.length,
        C ((2 : ℤ) ^ (ds.take j).sum) * X ^ (ds.length - 1 - j)) -
        C ((2 : ℤ) ^ ds.sum)).degree < (C (x : ℤ) * X ^ ds.length).degree := by
      rw [degree_C_mul_X_pow ds.length hx0, ← mem_degreeLT]
      refine Submodule.sub_mem _ (Submodule.sum_mem _ (fun j _ => ?_)) ?_
      · rw [mem_degreeLT]
        exact lt_of_le_of_lt (degree_C_mul_X_pow_le _ _)
          (by exact_mod_cast (show ds.length - 1 - j < ds.length by omega))
      · rw [mem_degreeLT]
        exact lt_of_le_of_lt degree_C_le (by exact_mod_cast hn)
    refine ⟨?_, ?_, ?_⟩
    · show ((ds.foldl (fun (s : ℤ[X] × ℤ) (d : ℕ) => (X * s.1 + C s.2, s.2 * (2 : ℤ) ^ d))
          (C (x : ℤ), (1 : ℤ))).1 -
        C (ds.foldl (fun (s : ℤ[X] × ℤ) (d : ℕ) => (X * s.1 + C s.2, s.2 * (2 : ℤ) ^ d))
          (C (x : ℤ), (1 : ℤ))).2).eval 3 = 0
      rw [eval_sub, eval_C, B ds x (C (x : ℤ)) 1 hA (by simp), sub_self]
    · rw [P1, add_sub_assoc, natDegree_add_eq_left_of_degree_lt hq,
        natDegree_C_mul_X_pow ds.length _ hx0]
    · rw [P1, add_sub_assoc, leadingCoeff_add_of_degree_lt' hq, leadingCoeff_C_mul_X_pow]
  · show X * C (1 : ℤ) + C (1 : ℤ) - C ((1 : ℤ) * 2 ^ 2) = X - C 3
    have h4 : (C ((1 : ℤ) * 2 ^ 2) : ℤ[X]) = C 1 + C 3 := by
      rw [← C_add]
      norm_num
    rw [h4, C_1]
    ring
  · show X * (X * (X * C (17 : ℤ) + C (1 : ℤ)) + C ((1 : ℤ) * 2 ^ 2)) +
        C ((1 : ℤ) * 2 ^ 2 * 2 ^ 3) - C ((1 : ℤ) * 2 ^ 2 * 2 ^ 3 * 2 ^ 4) =
      C 17 * X ^ 3 + X ^ 2 + C 4 * X - C 480
    have ha : (C ((1 : ℤ) * 2 ^ 2) : ℤ[X]) = C 4 := by norm_num
    have hb : (C ((1 : ℤ) * 2 ^ 2 * 2 ^ 3) : ℤ[X]) = C 32 := by norm_num
    have hc : (C ((1 : ℤ) * 2 ^ 2 * 2 ^ 3 * 2 ^ 4) : ℤ[X]) = C 32 + C 480 := by
      rw [← C_add]
      norm_num
    rw [ha, hb, hc, C_1]
    ring
