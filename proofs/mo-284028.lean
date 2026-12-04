import OMAStatements.S_mo_284028
import Mathlib

/-!
All four claims are finite computations with `ord m i = m 0 * ray i 0 + m 1 * ray i 1 +
m 2 * ray i 2`. The vector `(0, 0, 1)` has orders `0, 0, 2` on the rays `0, 1, 3`; any such `m`
has `m 0 = m 1 = 0` and `m 2 = 1`, hence order `1` on ray `4`. The relative canonical divisor has
coefficients `0, 0, 0, 3, 2`, and on the five charts it is given by the vectors `(0, 3, 0)`,
`(3, 0, 0)`, `(0, 0, 2)`, `(0, 1, 1)`, `(1, 0, 1)`.
-/

open OMA.S_mo_284028 in
theorem OMA.solution : type_of% @OMA.S_mo_284028.main := by
  have hord : ∀ (m : M) (i : Fin 5),
      ord m i = m 0 * ray i 0 + m 1 * ray i 1 + m 2 * ray i 2 :=
    fun m i => Fin.sum_univ_three _
  refine ⟨⟨![0, 0, 1], ?_, ?_, ?_⟩, ?_, ?_, ?_⟩
  · simp [hord, ray]
  · simp [hord, ray]
  · simp [hord, ray]
  · intro m h0 h1 h3
    have h4 : ord m 4 = 1 := by
      rw [hord] at h0 h1 h3 ⊢
      simp [ray] at h0 h1 h3 ⊢
      omega
    rw [h4]
    norm_num
  · funext i
    fin_cases i <;> simp [relativeK, hord, ray]
  · intro c hc
    simp only [charts, List.mem_cons, List.mem_nil_iff, or_false] at hc
    rcases hc with rfl | rfl | rfl | rfl | rfl
    · exact ⟨![0, 3, 0], by simp [relativeK, hord, ray]⟩
    · exact ⟨![3, 0, 0], by simp [relativeK, hord, ray]⟩
    · exact ⟨![0, 0, 2], by simp [relativeK, hord, ray]⟩
    · exact ⟨![0, 1, 1], by simp [relativeK, hord, ray]⟩
    · exact ⟨![1, 0, 1], by simp [relativeK, hord, ray]⟩
