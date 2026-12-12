import OMAStatements.S_mo_337273
import Mathlib

/-!
A nonzero frequency contributes at least one to the sum. The first unit vector
attains this bound. Continuity at zero gives both diameter assertions.
-/

open OMA.S_mo_337273 Filter in
theorem OMA.solution : type_of% @OMA.S_mo_337273.main := by
  intro N hN
  have near : ∀ c : ℝ, Real.pi ^ 2 < c →
      ∃ e : ℝ, 0 < e ∧ e ≤ 1 ∧ torusDiamSq N e < c := by
    intro c hc
    have h : Continuous (torusDiamSq N) := by unfold torusDiamSq; fun_prop
    have h0 : torusDiamSq N 0 < c := by simpa [torusDiamSq] using hc
    have ht : Tendsto (torusDiamSq N) (nhdsWithin 0 (Set.Ioi 0)) (nhds (torusDiamSq N 0)) :=
      h.continuousWithinAt
    have he : ∀ᶠ e : ℝ in nhdsWithin 0 (Set.Ioi 0), 0 < e := self_mem_nhdsWithin
    have hl : ∀ᶠ e : ℝ in nhdsWithin 0 (Set.Ioi 0), e ≤ 1 :=
      (Iic_mem_nhds (show (0 : ℝ) < 1 by norm_num) : Set.Iic (1 : ℝ) ∈ nhds 0)
        |> fun hle => mem_nhdsWithin_of_mem_nhds hle
    exact (he.and (hl.and (ht.eventually (gt_mem_nhds h0)))).exists
  refine ⟨?_, near, ?_⟩
  · intro e he he1
    let o : Fin N := ⟨0,hN⟩
    constructor
    · intro k hk
      obtain ⟨i,hi⟩ := Function.ne_iff.mp hk
      change k i ≠ 0 at hi
      have hs : (1 : ℝ) ≤ (k i : ℝ) ^ 2 := by
        have hz : (1 : ℤ) ≤ k i ^ 2 := by
          have := sq_pos_of_ne_zero hi
          omega
        exact_mod_cast hz
      unfold torusEigenvalue
      by_cases hio : i = o
      · subst i
        exact hs.trans (le_add_of_nonneg_right (by positivity))
      have hsum := Finset.single_le_sum
        (f := fun j => (k j : ℝ) ^ 2) (fun j _ => sq_nonneg _)
        (Finset.mem_erase.mpr ⟨hio, Finset.mem_univ i⟩)
      have hinv : 1 ≤ e⁻¹ := (one_le_inv₀ he).mpr he1
      exact le_add_of_nonneg_of_le (sq_nonneg _)
        (one_le_mul_of_one_le_of_one_le (one_le_pow₀ hinv) (hs.trans hsum))
    · refine ⟨fun i => if i = o then 1 else 0, ?_, ?_⟩
      · intro hz
        simpa using congrFun hz o
      · change ((↑(if o = o then (1 : ℤ) else 0) : ℝ) ^ 2) + e⁻¹ ^ 2 *
          ∑ j ∈ Finset.univ.erase o, (↑(if j = o then (1 : ℤ) else 0) : ℝ) ^ 2 = 1
        rw [Finset.sum_eq_zero (fun j hj => by simp [(Finset.mem_erase.mp hj).1])]
        norm_num
  · intro c hc
    by_contra! h
    obtain ⟨e,he,he1,hl⟩ := near c h
    have hp : 0 < torusDiamSq N e := by unfold torusDiamSq; positivity
    exact hl.not_ge ((div_le_one hp).mp (hc e he he1))
