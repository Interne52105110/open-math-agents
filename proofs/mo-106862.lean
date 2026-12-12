import OMAStatements.S_mo_106862
import Mathlib

/-!
The statement is false. The four inequalities `x - 2 ≥ 0`, `3 - x ≥ 0`, `y ≥ 0`, `1 - y ≥ 0`
define the rectangle `[2, 3] × [0, 1]` of area `1 < ⊤`. For `k = 1` every grid cube lies in
`[-1, 1]²`, so none meets the set, the cover is empty and has volume `0 < 1`.
-/

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_106862.main) := by
  intro h
  let P : List (List (ℤ × ℕ × ℕ)) :=
    [[(1, 1, 0), (-2, 0, 0)], [(3, 0, 0), (-1, 1, 0)], [(1, 0, 1)], [(1, 0, 0), (-1, 0, 1)]]
  have hmem : ∀ z : ℝ × ℝ, z ∈ OMA.S_mo_106862.semialgSet P ↔
      (2 ≤ z.1 ∧ z.1 ≤ 3) ∧ (0 ≤ z.2 ∧ z.2 ≤ 1) := by
    intro z
    constructor
    · intro hz
      have h' : ∀ p ∈ P, 0 ≤ OMA.S_mo_106862.evalPoly2 p z := hz
      simp [P, OMA.S_mo_106862.evalPoly2] at h'
      obtain ⟨h1, h2, h3, h4⟩ := h'
      refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith
    · rintro ⟨⟨h1, h2⟩, h3, h4⟩
      show ∀ p ∈ P, 0 ≤ OMA.S_mo_106862.evalPoly2 p z
      simp [P, OMA.S_mo_106862.evalPoly2]
      refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith
  have hS : OMA.S_mo_106862.semialgSet P = Set.Icc (2 : ℝ) 3 ×ˢ Set.Icc (0 : ℝ) 1 := by
    ext z
    exact (hmem z).trans Iff.rfl
  have hvol : MeasureTheory.volume (OMA.S_mo_106862.semialgSet P) = 1 := by
    rw [hS, MeasureTheory.Measure.volume_eq_prod, MeasureTheory.Measure.prod_prod,
      Real.volume_Icc, Real.volume_Icc]
    norm_num
  have hcover : OMA.S_mo_106862.truncatedGridCover (OMA.S_mo_106862.semialgSet P) 1 = ∅ := by
    rw [Set.eq_empty_iff_forall_notMem]
    intro z hz
    simp only [OMA.S_mo_106862.truncatedGridCover, Set.mem_iUnion] at hz
    obtain ⟨i, hi, j, -, ⟨w, hwS, hwC⟩, -⟩ := hz
    rw [Finset.mem_Ico] at hi
    have hw1 := (hmem w).1 hwS
    have hw2 : w.1 ≤ ((i + 1 : ℤ) : ℝ) / ((1 : ℕ) : ℝ) :=
      (Set.mem_Icc.1 (Set.mem_prod.1 hwC).1).2
    rw [Nat.cast_one, div_one] at hw2
    have hi2 : i + 1 ≤ 1 := by
      norm_num at hi
      omega
    have hi3 : ((i + 1 : ℤ) : ℝ) ≤ 1 := by exact_mod_cast hi2
    linarith [hw1.1.1]
  have key := h P (by rw [hvol]; exact ENNReal.one_lt_top) 1 le_rfl
  rw [hcover, MeasureTheory.measure_empty, hvol] at key
  exact absurd key (by norm_num)
