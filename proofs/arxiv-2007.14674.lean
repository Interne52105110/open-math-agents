import OMAStatements.S_arxiv_2007_14674

theorem OMA.solution : type_of% @OMA.S_arxiv_2007_14674.main := by
  intro A _ _ B C S t hS ht
  have hBt : B * t = t * B := (ht B).eq.symm
  have hSt : S * t = t * S := (ht S).eq.symm
  have hC : C = S * S - B * B := by
    rw [hS]
    abel
  have key : (t - (B + S)) * (t - (B - S)) + (t - (B - S)) * (t - (B + S))
      = (t * t - 2 * t * B - C) + (t * t - 2 * t * B - C) := by
    rw [hC]
    simp only [mul_sub, sub_mul, mul_add, add_mul, hBt, hSt, two_mul]
    abel
  dsimp only
  refine ⟨?_, ?_⟩
  · rw [key, ← two_smul ℚ (t * t - 2 * t * B - C), smul_smul]
    norm_num
  · intro hBS
    have hSB : S * B = B * S := hBS.eq.symm
    constructor
    · rw [hC]
      simp only [mul_sub, sub_mul, add_mul, hBt, hSt, hSB, two_mul]
      abel
    · rw [hC]
      simp only [mul_sub, sub_mul, mul_add, add_mul, hBt, hSt, hSB, two_mul]
      abel
