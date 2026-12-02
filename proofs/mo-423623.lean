import OMAStatements.S_mo_423623
import Mathlib

/-!
The vertex bounds are direct since `n / 2 ≥ 1`. For the covering, a convex combination of the
vertices with weights `w` has `j`-th coordinate `b + w (some j) * s`. If the coordinates of `x`
sum to at most `n / 2`, the weights `x i / (n / 2)` exhibit `x` in the first simplex. Otherwise
the numbers `1 - x i` sum to less than `n / 2`, and the weights `(1 - x i) / (n / 2)` exhibit `x`
in the second simplex.
-/

theorem OMA.solution : type_of% @OMA.S_mo_423623.main := by
  intro n hn r
  have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hr1 : (1 : ℝ) ≤ r := by
    show (1 : ℝ) ≤ (n : ℝ) / 2
    linarith
  have hrpos : 0 < r := by linarith
  have hrn : r + r = n := by
    show (n : ℝ) / 2 + (n : ℝ) / 2 = n
    ring
  refine ⟨fun v j => ?_, fun x hx => ?_⟩
  · rcases v with _ | i
    · show |(0 : ℝ)| ≤ r ∧ |(1 : ℝ)| ≤ r
      exact ⟨abs_le.mpr ⟨by linarith, by linarith⟩, abs_le.mpr ⟨by linarith, by linarith⟩⟩
    · show |(0 : ℝ) + (if i = j then r else 0)| ≤ r ∧
        |(1 : ℝ) + (if i = j then -r else 0)| ≤ r
      by_cases hij : i = j
      · rw [if_pos hij, if_pos hij]
        exact ⟨abs_le.mpr ⟨by linarith, by linarith⟩, abs_le.mpr ⟨by linarith, by linarith⟩⟩
      · rw [if_neg hij, if_neg hij]
        exact ⟨abs_le.mpr ⟨by linarith, by linarith⟩, abs_le.mpr ⟨by linarith, by linarith⟩⟩
  · have hx0 : ∀ j, 0 ≤ x j := fun j => (hx j).1
    have hx1 : ∀ j, x j ≤ 1 := fun j => (hx j).2
    have hgen : ∀ (b s : ℝ) (w : Option (Fin n) → ℝ), (∀ v, 0 ≤ w v) → ∑ v, w v = 1 →
        (∑ v, w v • OMA.S_mo_423623.vertices n b s v) ∈
          convexHull ℝ (Set.range (OMA.S_mo_423623.vertices n b s)) :=
      fun b s w hw0 hw1 => (convex_convexHull ℝ _).sum_mem (fun v _ => hw0 v) hw1
        (fun v _ => subset_convexHull ℝ _ (Set.mem_range_self v))
    have hcoord : ∀ (b s : ℝ) (w : Option (Fin n) → ℝ) (j : Fin n), ∑ v, w v = 1 →
        (∑ v, w v • OMA.S_mo_423623.vertices n b s v) j = b + w (some j) * s := by
      intro b s w j hw1
      rw [Finset.sum_apply, Fintype.sum_option]
      show w none • b + ∑ i, w (some i) • (b + if i = j then s else 0) = b + w (some j) * s
      have e : ∀ i, w (some i) • (b + if i = j then s else 0) =
          w (some i) * b + if i = j then w (some i) * s else 0 := by
        intro i
        by_cases hij : i = j
        · rw [if_pos hij, if_pos hij, smul_eq_mul, mul_add]
        · rw [if_neg hij, if_neg hij, smul_eq_mul, add_zero, add_zero]
      rw [Finset.sum_congr rfl fun i _ => e i, Finset.sum_add_distrib, Finset.sum_ite_eq',
        if_pos (Finset.mem_univ j), ← Finset.sum_mul, smul_eq_mul]
      rw [Fintype.sum_option] at hw1
      linear_combination b * hw1
    by_cases hsum : ∑ j, x j ≤ r
    · left
      obtain ⟨w, hwn, hws⟩ : ∃ w : Option (Fin n) → ℝ,
          w none = 1 - (∑ j, x j) / r ∧ ∀ i, w (some i) = x i / r :=
        ⟨fun v => Option.elim v (1 - (∑ j, x j) / r) (fun i => x i / r), rfl, fun _ => rfl⟩
      have hw1 : ∑ v, w v = 1 := by
        rw [Fintype.sum_option, hwn, Finset.sum_congr rfl fun i _ => hws i, ← Finset.sum_div]
        ring
      have hw0 : ∀ v, 0 ≤ w v := by
        intro v
        rcases v with _ | i
        · rw [hwn]
          exact sub_nonneg.mpr ((div_le_one hrpos).mpr hsum)
        · rw [hws]
          exact div_nonneg (hx0 i) hrpos.le
      have hxeq : x = ∑ v, w v • OMA.S_mo_423623.vertices n 0 r v := by
        funext j
        rw [hcoord 0 r w j hw1, hws, zero_add, div_mul_cancel₀ _ hrpos.ne']
      rw [hxeq]
      exact hgen 0 r w hw0 hw1
    · right
      have hsum' : r < ∑ j, x j := not_le.mp hsum
      obtain ⟨w, hwn, hws⟩ : ∃ w : Option (Fin n) → ℝ,
          w none = 1 - (∑ j, (1 - x j)) / r ∧ ∀ i, w (some i) = (1 - x i) / r :=
        ⟨fun v => Option.elim v (1 - (∑ j, (1 - x j)) / r) (fun i => (1 - x i) / r), rfl,
          fun _ => rfl⟩
      have hs : ∑ j, (1 - x j) = (n : ℝ) - ∑ j, x j := by
        rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul, mul_one]
      have hw1 : ∑ v, w v = 1 := by
        rw [Fintype.sum_option, hwn, Finset.sum_congr rfl fun i _ => hws i, ← Finset.sum_div]
        ring
      have hw0 : ∀ v, 0 ≤ w v := by
        intro v
        rcases v with _ | i
        · rw [hwn]
          refine sub_nonneg.mpr ((div_le_one hrpos).mpr ?_)
          rw [hs]
          linarith
        · rw [hws]
          exact div_nonneg (by linarith [hx1 i]) hrpos.le
      have hxeq : x = ∑ v, w v • OMA.S_mo_423623.vertices n 1 (-r) v := by
        funext j
        rw [hcoord 1 (-r) w j hw1, hws, mul_neg, div_mul_cancel₀ _ hrpos.ne']
        ring
      rw [hxeq]
      exact hgen 1 (-r) w hw0 hw1
