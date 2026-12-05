import OMAStatements.S_mo_411905
import Mathlib

/-!
Part 1: take an eigenvector v and an index i maximizing |v j| / w j (= m). Row i gives
(A i i - mu) v i = - sum_{j != i} A i j v j, so |A i i - mu| m w i <= m sum |A i j| w j < m A i i w i,
hence |A i i - mu| < A i i and Re mu >= A i i - |A i i - mu| > 0.
Part 2: A = [[1,2],[2,10]] with weights (1, 2/5).
-/

theorem OMA.solution : type_of% @OMA.S_mo_411905.main := by
  refine ⟨fun n A _ hex μ hμ => ?_, ?_⟩
  · obtain ⟨w, hwd⟩ := hex
    unfold OMA.S_mo_411905.weightedDominance at hwd
    obtain ⟨hw, hdom⟩ := hwd
    obtain ⟨v, hv⟩ := hμ.exists_hasEigenvector
    have hv0 : v ≠ 0 := hv.right
    have hrow : ∀ i, ∑ j, (A i j : ℂ) * v j = μ * v i := by
      intro i
      have := congrFun hv.apply_eq_smul i
      rw [Matrix.toLin'_apply] at this
      simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Pi.smul_apply, smul_eq_mul] at this
      exact this
    obtain ⟨j0, hj0⟩ := Function.ne_iff.1 hv0
    obtain ⟨i, -, hi⟩ := Finset.exists_max_image Finset.univ (fun j => ‖v j‖ / w j)
      ⟨j0, Finset.mem_univ _⟩
    obtain ⟨m, hmdef⟩ : ∃ m, m = ‖v i‖ / w i := ⟨_, rfl⟩
    have hvj : ∀ j, ‖v j‖ ≤ m * w j := fun j => by
      have := hi j (Finset.mem_univ _)
      rw [← hmdef, div_le_iff₀ (hw j)] at this
      exact this
    have hm : 0 < m := by
      have h1 : 0 < ‖v j0‖ := norm_pos_iff.2 hj0
      have := hvj j0
      by_contra hcon
      rw [not_lt] at hcon
      nlinarith [hw j0]
    have hvi : ‖v i‖ = m * w i := by rw [hmdef, div_mul_cancel₀ _ (hw i).ne']
    have hsplit := hrow i
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)] at hsplit
    have hS : ‖∑ j ∈ Finset.univ.erase i, (A i j : ℂ) * v j‖ ≤
        m * ∑ j ∈ Finset.univ.erase i, |A i j| * w j := by
      rw [Finset.mul_sum]
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum (fun j _ => ?_))
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      have := mul_le_mul_of_nonneg_left (hvj j) (abs_nonneg (A i j))
      linarith
    have hkey : ‖(A i i : ℂ) - μ‖ * (m * w i) ≤
        m * ∑ j ∈ Finset.univ.erase i, |A i j| * w j := by
      have he : ((A i i : ℂ) - μ) * v i = -(∑ j ∈ Finset.univ.erase i, (A i j : ℂ) * v j) := by
        linear_combination hsplit
      rw [← hvi, ← norm_mul, he, norm_neg]
      exact hS
    have hd := hdom i
    have hlt : ‖(A i i : ℂ) - μ‖ < A i i := by
      have h1 := mul_lt_mul_of_pos_left hd hm
      have h2 : 0 < m * w i := mul_pos hm (hw i)
      by_contra hc
      rw [not_lt] at hc
      nlinarith
    have hre := Complex.re_le_norm ((A i i : ℂ) - μ)
    simp only [Complex.sub_re, Complex.ofReal_re] at hre
    linarith
  · refine ⟨!![1, 2; 2, 10], ?_, ?_, ⟨0, ?_⟩, ![1, 2 / 5], ?_⟩
    · exact Matrix.IsSymm.ext (fun i j => by fin_cases i <;> fin_cases j <;> rfl)
    · intro i
      fin_cases i <;> norm_num
    · unfold OMA.S_mo_411905.rowRadius
      rw [Finset.sum_erase_eq_sub (Finset.mem_univ _), Fin.sum_univ_two]
      norm_num
    · unfold OMA.S_mo_411905.weightedDominance
      refine ⟨fun i => ?_, fun i => ?_⟩
      · fin_cases i <;> norm_num
      · rw [Finset.sum_erase_eq_sub (Finset.mem_univ _), Fin.sum_univ_two]
        fin_cases i <;> norm_num
