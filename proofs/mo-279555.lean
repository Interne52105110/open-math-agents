import OMAStatements.S_mo_279555
import Mathlib

/-!
Direct computation. Write the matrix as `!![a, b; c, d]` and the vectors as `![x, y]`; the
products with the nilpotent block are evaluated by `simp`, and reading off entries gives the
conditions `c = 0, d = a`, `y = 0` and `x = 0` respectively. The determinant is `2 - 1 = 1`.
-/

theorem OMA.solution : type_of% @OMA.S_mo_279555.main := by
  intro K _
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro M
    constructor
    · intro h
      obtain ⟨a, b, c, d, rfl⟩ : ∃ a b c d : K, M = !![a, b; c, d] :=
        ⟨_, _, _, _, Matrix.eta_fin_two M⟩
      have hc : c = 0 := by
        simpa [OMA.S_mo_279555.nilpotent] using (congrFun (congrFun h 0) 0).symm
      have hd : d = a := by
        simpa [OMA.S_mo_279555.nilpotent] using (congrFun (congrFun h 0) 1).symm
      subst hc hd
      refine ⟨(_, _), rfl, ?_⟩
      rintro ⟨p, q⟩ hpq
      refine Prod.ext ?_ ?_
      · simpa using (congrFun (congrFun hpq 0) 0).symm
      · simpa using (congrFun (congrFun hpq 0) 1).symm
    · rintro ⟨⟨p, q⟩, rfl, -⟩
      simp [OMA.S_mo_279555.nilpotent]
  · intro v
    obtain ⟨x, y, rfl⟩ : ∃ x y : K, v = ![x, y] :=
      ⟨v 0, v 1, by ext i; fin_cases i <;> rfl⟩
    constructor
    · intro h
      have hy : y = 0 := by
        simpa [OMA.S_mo_279555.nilpotent] using congrFun h 0
      subst hy
      refine ⟨x, rfl, ?_⟩
      intro a ha
      simpa using (congrFun ha 0).symm
    · rintro ⟨a, ha, -⟩
      have hy : y = 0 := by simpa using congrFun ha 1
      subst hy
      ext i
      fin_cases i <;> simp [OMA.S_mo_279555.nilpotent]
  · intro v
    obtain ⟨x, y, rfl⟩ : ∃ x y : K, v = ![x, y] :=
      ⟨v 0, v 1, by ext i; fin_cases i <;> rfl⟩
    constructor
    · intro h
      have hx : x = 0 := by
        simpa [OMA.S_mo_279555.nilpotent] using congrFun h 1
      subst hx
      refine ⟨y, rfl, ?_⟩
      intro a ha
      simpa using (congrFun ha 1).symm
    · rintro ⟨a, ha, -⟩
      have hx : x = 0 := by simpa using congrFun ha 0
      subst hx
      ext i
      fin_cases i <;> simp [OMA.S_mo_279555.nilpotent]
  · rw [Matrix.det_fin_two_of]
    norm_num
