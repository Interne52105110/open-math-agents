import OMAStatements.S_mo_511509
import Mathlib

/-!
First part: Cauchy-Schwarz applied to the indicator of the support and the absolute values of
the entries. Second part: the difference of two diagonal 0/1 matrices is supported on the
diagonal entries indexed by `s ∪ t`.
-/

theorem OMA.solution : type_of% @OMA.S_mo_511509.main := by
  refine ⟨?_, ?_⟩
  · intro n P Q d
    have hcs := Real.sum_mul_le_sqrt_mul_sqrt (Finset.univ : Finset (Fin n × Fin n))
      (fun ij => if d ij.1 ij.2 ≠ 0 then (1 : ℝ) else 0) (fun ij => |d ij.1 ij.2|)
    have h1 : ∑ ij : Fin n × Fin n, (if d ij.1 ij.2 ≠ 0 then (1 : ℝ) else 0) * |d ij.1 ij.2|
        = ∑ ij : Fin n × Fin n, |d ij.1 ij.2| := by
      refine Finset.sum_congr rfl fun ij _ => ?_
      by_cases h : d ij.1 ij.2 = 0
      · simp [h]
      · simp [h]
    have h2 : ∑ ij : Fin n × Fin n, (if d ij.1 ij.2 ≠ 0 then (1 : ℝ) else 0) ^ 2
        = ((OMA.S_mo_511509.support d).card : ℝ) := by
      unfold OMA.S_mo_511509.support
      rw [Finset.card_filter, Nat.cast_sum]
      refine Finset.sum_congr rfl fun ij _ => ?_
      obtain ⟨i, j⟩ := ij
      by_cases h : d i j = 0
      · simp [h]
      · simp [h]
    have h3 : ∑ ij : Fin n × Fin n, |d ij.1 ij.2| ^ 2
        = ∑ ij : Fin n × Fin n, (d ij.1 ij.2) ^ 2 := by
      simp only [sq_abs]
    rw [h1, h2, h3] at hcs
    exact hcs
  · intro n s t P Q
    have hsub : OMA.S_mo_511509.support (P - Q) ⊆ (s ∪ t).image (fun i => (i, i)) := by
      rintro ⟨i, j⟩ h
      unfold OMA.S_mo_511509.support at h
      rw [Finset.mem_filter] at h
      have h' : (P - Q) i j ≠ 0 := h.2
      rw [Finset.mem_image]
      by_cases hij : i = j
      · subst hij
        refine ⟨i, ?_, rfl⟩
        by_contra hi
        rw [Finset.mem_union, not_or] at hi
        exact h' (by simp [P, Q, hi.1, hi.2])
      · exact absurd (by simp [P, Q, hij]) h'
    calc (OMA.S_mo_511509.support (P - Q)).card
        ≤ ((s ∪ t).image (fun i => (i, i))).card := Finset.card_le_card hsub
      _ ≤ (s ∪ t).card := Finset.card_image_le
      _ ≤ s.card + t.card := Finset.card_union_le s t
