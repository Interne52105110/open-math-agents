import OMAStatements.S_mo_495103

/-!
The statement is false, already for `𝕜 = ℝ`, `p = 1` and `X = ℓ¹`.

Let `H = {eₙ / (n + 1)}`, where `eₙ` are the unit vectors of `ℓ¹`.

* `H` is bounded.
* For `ε > 0` all but finitely many elements of `H` have norm at most `ε`, so `H` is contained in
  `Hε + closedBall 0 ε` with `Hε` finite, and finite sets are `1`-limited (sum the finitely many
  summable sequences `n ↦ ‖fₙ x‖`).
* `H` is not `1`-limited: the coordinate functionals are weak-star `1`-summable, and an envelope
  `α` would satisfy `α n ≥ 1 / (n + 1)`, which is not summable.

`ℓ¹` is taken over a copy of `ℕ` in an arbitrary universe, because the statement quantifies over
a universe.
-/

open scoped ENNReal Pointwise
open OMA.S_mo_495103

namespace MO495103

universe u

/-- The Banach space `ℓ¹`, indexed by a copy of `ℕ` in the universe `u`. -/
abbrev X : Type u := lp (fun _ : ULift.{u} ℕ => ℝ) 1

/-- The coordinate functionals. -/
noncomputable def coord (n : ℕ) : StrongDual ℝ X.{u} :=
  LinearMap.mkContinuous
    { toFun := fun x => x ⟨n⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl } 1
    (fun x => by
      rw [one_mul]
      exact lp.norm_apply_le_norm one_ne_zero x ⟨n⟩)

theorem pos_one : 0 < (1 : ℝ≥0∞).toReal := by simp

theorem memℓp_down {g : ULift.{u} ℕ → ℝ} (h : Memℓp g 1) : Memℓp (fun n : ℕ => g ⟨n⟩) 1 := by
  rw [memℓp_gen_iff pos_one] at h ⊢
  exact (Equiv.ulift.symm.summable_iff (f := fun i => ‖g i‖ ^ (1 : ℝ≥0∞).toReal)).mpr h

theorem coord_summable : WeakStarPSummable (𝕜 := ℝ) (X := X.{u}) 1 coord :=
  fun x => memℓp_down (lp.memℓp x)

/-- The elements `eₙ / (n + 1)`. -/
noncomputable def xs (n : ℕ) : X.{u} := lp.single 1 ⟨n⟩ (1 / ((n + 1 : ℕ) : ℝ))

theorem norm_xs (n : ℕ) : ‖(xs n : X.{u})‖ = 1 / ((n + 1 : ℕ) : ℝ) := by
  rw [xs, lp.norm_single one_pos, Real.norm_of_nonneg (by positivity)]

theorem coord_xs (n : ℕ) : coord n (xs n : X.{u}) = 1 / ((n + 1 : ℕ) : ℝ) :=
  lp.single_apply_self 1 _ _

theorem bounded : Bornology.IsBounded (Set.range (xs : ℕ → X.{u})) := by
  refine isBounded_iff_forall_norm_le.mpr ⟨1, ?_⟩
  rintro _ ⟨n, rfl⟩
  rw [norm_xs, div_le_one (by positivity)]
  exact_mod_cast Nat.succ_pos n

theorem finite_limited {Y : Type u} [NormedAddCommGroup Y] [NormedSpace ℝ Y] (S : Set Y)
    (hS : S.Finite) : IsPLimited (𝕜 := ℝ) 1 S := by
  intro f hf
  refine ⟨fun n => ∑ x ∈ hS.toFinset, ‖f n x‖, ?_, fun x hx n => ?_⟩
  · refine Memℓp.finsetSum hS.toFinset fun x _ => ?_
    have h := hf x
    rw [memℓp_gen_iff pos_one] at h ⊢
    simpa using h
  · exact Finset.single_le_sum (f := fun y => ‖f n y‖) (fun y _ => norm_nonneg _)
      (hS.mem_toFinset.mpr hx)

theorem approx (ε : ℝ) (hε : 0 < ε) : ∃ Hε : Set X.{u}, IsPLimited (𝕜 := ℝ) 1 Hε ∧
    Set.range (xs : ℕ → X.{u}) ⊆ Hε + Metric.closedBall (0 : X.{u}) ε := by
  refine ⟨insert 0 (xs '' (Finset.range ⌈1 / ε⌉₊ : Set ℕ)),
    finite_limited _ ((Set.Finite.image xs (Finset.finite_toSet _)).insert 0), ?_⟩
  rintro _ ⟨n, rfl⟩
  by_cases hn : n < ⌈1 / ε⌉₊
  · exact Set.mem_add.mpr ⟨xs n, Or.inr ⟨n, Finset.mem_coe.mpr (Finset.mem_range.mpr hn), rfl⟩, 0,
      Metric.mem_closedBall_self hε.le, add_zero _⟩
  · refine Set.mem_add.mpr ⟨0, Or.inl rfl, xs n, ?_, zero_add _⟩
    rw [mem_closedBall_zero_iff, norm_xs, div_le_iff₀ (by positivity)]
    have h1 : 1 / ε ≤ (⌈1 / ε⌉₊ : ℝ) := Nat.le_ceil _
    have h2 : (⌈1 / ε⌉₊ : ℝ) ≤ n := by exact_mod_cast not_lt.mp hn
    have h3 : 1 ≤ ε * (n : ℝ) := (div_le_iff₀' hε).mp (h1.trans h2)
    push_cast
    linarith

theorem not_limited : ¬ IsPLimited (𝕜 := ℝ) 1 (Set.range (xs : ℕ → X.{u})) := by
  intro h
  obtain ⟨α, hα, hle⟩ := h coord coord_summable
  have h1 : ∀ n : ℕ, 1 / ((n + 1 : ℕ) : ℝ) ≤ ‖α n‖ := by
    intro n
    have h2 := hle (xs n) ⟨n, rfl⟩ n
    rw [coord_xs, Real.norm_of_nonneg (by positivity)] at h2
    exact h2.trans (Real.le_norm_self _)
  rw [memℓp_gen_iff pos_one] at hα
  have h3 : Summable fun n : ℕ => ‖α n‖ := by simpa using hα
  have h4 : Summable fun n : ℕ => 1 / ((n + 1 : ℕ) : ℝ) :=
    Summable.of_nonneg_of_le (fun n => by positivity) h1 h3
  exact Real.not_summable_one_div_natCast ((summable_nat_add_iff 1).mp h4)

end MO495103

open MO495103 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_495103.main) := by
  intro H
  exact not_limited (H ℝ X 1 le_rfl ENNReal.one_lt_top (Set.range xs) bounded approx)
