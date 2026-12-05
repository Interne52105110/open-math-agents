import OMAStatements.S_mo_426031
import Mathlib

/-!
Counterexample in dimension 2 with n = 2: J is the rotation by a quarter turn and A = diag(1, -1).
A reflection anticommutes with J, so J * A * J = A and the linear part is 0: its kernel is the whole
plane, spanned by the standard basis e. The reflections r 0 = [[0,-1],[-1,0]] and r 1 = [[0,1],[1,0]]
satisfy every condition (the orthogonal complement of e i and J e i is zero), but
B = r 0 * r 1 * A = diag(-1, 1) has determinant -1.
-/

open Matrix in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_426031.main) := by
  intro h
  have hJ : (!![0, -1; 1, 0] : Matrix (Fin 2) (Fin 2) ℝ) * !![0, -1; 1, 0] = -1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  have hA : (!![1, 0; 0, -1] : Matrix (Fin 2) (Fin 2) ℝ).transpose * !![1, 0; 0, -1] = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  have hli : LinearIndependent ℝ (![![1, 0], ![0, 1]] : Fin 2 → Fin 2 → ℝ) := by
    rw [LinearIndependent.pair_iff']
    · intro a ha
      have h1 := congrFun ha 1
      simp at h1
    · intro hx
      have h0 := congrFun hx 0
      simp at h0
  have hdot : ∀ i j : Fin 2, dotProduct ((![![1, 0], ![0, 1]] : Fin 2 → Fin 2 → ℝ) i)
      ((![![1, 0], ![0, 1]] : Fin 2 → Fin 2 → ℝ) j) = if i = j then 1 else 0 := by
    intro i j
    fin_cases i <;> fin_cases j <;> simp [dotProduct, Fin.sum_univ_two]
  have hlp : OMA.S_mo_426031.linearPart (!![0, -1; 1, 0] : Matrix (Fin 2) (Fin 2) ℝ)
      !![1, 0; 0, -1] = 0 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [OMA.S_mo_426031.linearPart]
  have hker : ∀ v : Fin 2 → ℝ, (OMA.S_mo_426031.linearPart (!![0, -1; 1, 0] : Matrix (Fin 2) (Fin 2) ℝ)
      !![1, 0; 0, -1]).transpose *ᵥ v = 0 ↔
      v ∈ Submodule.span ℝ (Set.range (![![1, 0], ![0, 1]] : Fin 2 → Fin 2 → ℝ)) := by
    intro v
    rw [hlp]
    simp only [Matrix.transpose_zero, Matrix.zero_mulVec, true_iff]
    have hv : v = v 0 • (![![1, 0], ![0, 1]] : Fin 2 → Fin 2 → ℝ) 0 +
        v 1 • (![![1, 0], ![0, 1]] : Fin 2 → Fin 2 → ℝ) 1 := by
      ext k
      fin_cases k <;> simp
    rw [hv]
    exact Submodule.add_mem _
      (Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self _)))
      (Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self _)))
  have hr : ∀ i : Fin 2,
      ((![!![0, -1; -1, 0], !![0, 1; 1, 0]] : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ) i).transpose *
          (![!![0, -1; -1, 0], !![0, 1; 1, 0]] : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ) i = 1 ∧
        (![!![0, -1; -1, 0], !![0, 1; 1, 0]] : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ) i *ᵥ
            (![![1, 0], ![0, 1]] : Fin 2 → Fin 2 → ℝ) i =
          -((!![0, -1; 1, 0] : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ
            (![![1, 0], ![0, 1]] : Fin 2 → Fin 2 → ℝ) i) ∧
        (![!![0, -1; -1, 0], !![0, 1; 1, 0]] : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ) i *ᵥ
            ((!![0, -1; 1, 0] : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ
              (![![1, 0], ![0, 1]] : Fin 2 → Fin 2 → ℝ) i) =
          -(![![1, 0], ![0, 1]] : Fin 2 → Fin 2 → ℝ) i ∧
        ∀ v : Fin 2 → ℝ, dotProduct v ((![![1, 0], ![0, 1]] : Fin 2 → Fin 2 → ℝ) i) = 0 →
          dotProduct v ((!![0, -1; 1, 0] : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ
            (![![1, 0], ![0, 1]] : Fin 2 → Fin 2 → ℝ) i) = 0 →
          (![!![0, -1; -1, 0], !![0, 1; 1, 0]] : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ) i *ᵥ v = v := by
    intro i
    fin_cases i <;> refine ⟨?_, ?_, ?_, fun v h1 h2 => ?_⟩
    all_goals first
      | (ext a b
         fin_cases a <;> fin_cases b <;> simp [Matrix.mul_apply, Fin.sum_univ_two])
      | (simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two] at h1 h2
         ext k
         fin_cases k <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, h1, h2])
      | (ext k
         fin_cases k <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two])
  have hdet := (h 2 2 !![0, -1; 1, 0] !![1, 0; 0, -1] ![![1, 0], ![0, 1]]
    ![!![0, -1; -1, 0], !![0, 1; 1, 0]] hJ hA hli hdot hker hr).2.1
  norm_num [List.ofFn_succ, Matrix.det_mul, Matrix.det_fin_two_of] at hdet
