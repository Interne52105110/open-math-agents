import OMAStatements.S_arxiv_2112_14803
import Mathlib

/-!
Every point of `line k` has first coordinate zero. A point of the twisted cubic on the line has
`t ^ 3 = 0`, so `t = 0`, and `t = 0` gives the point `(0,0,0,1)` with `a = 1`, `b = 0`.
The point `(1,0,0,0)` has nonzero first coordinate. The point `(0,1,k,0)` lies on the line but not
on the tangent, since its second coordinate is `1`.
-/

theorem OMA.solution : type_of% @OMA.S_arxiv_2112_14803.main := by
  intro F _ _ _ k _
  refine ⟨?_, ?_, ?_, ?_⟩
  · rintro x ⟨a, b, rfl⟩
    simp
  · intro t
    constructor
    · rintro ⟨a, b, h⟩
      have h0 := congrFun h 0
      simp only [Matrix.cons_val_zero] at h0
      exact (pow_eq_zero_iff (by norm_num)).mp h0
    · rintro rfl
      exact ⟨1, 0, by ext i; fin_cases i <;> simp⟩
  · rintro ⟨a, b, h⟩
    have h0 := congrFun h 0
    simp at h0
  · intro h
    have hm : (![0, 1, k, 0] : Fin 4 → F) ∈ OMA.S_arxiv_2112_14803.line k :=
      ⟨0, 1, by simp⟩
    rw [h] at hm
    exact one_ne_zero hm.2
