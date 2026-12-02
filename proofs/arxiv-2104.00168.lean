import OMAStatements.S_arxiv_2104_00168
import Mathlib

/-!
X lies in the centralizer of A iff A X = X A. For diag(a, b) with a ≠ b this forces X to be
diagonal, so the centralizer is spanned by the two diagonal matrix units. For the Jordan block
it forces X = x I + y N with N the nilpotent unit. Both pairs are linearly independent, giving
dimension 2. The scalar matrix a I is central, so its centralizer is everything, of dimension 4.
-/

theorem OMA.solution : type_of% @OMA.S_arxiv_2104_00168.main := by
  intro a b _ _ hab
  have mem : ∀ A X : Matrix (Fin 2) (Fin 2) ℂ,
      X ∈ OMA.S_arxiv_2104_00168.centralizer A ↔ A * X = X * A := by
    intro A X
    simp only [OMA.S_arxiv_2104_00168.centralizer, LinearMap.mem_ker, LinearMap.sub_apply,
      LinearMap.mulLeft_apply, LinearMap.mulRight_apply, sub_eq_zero]
  have two : ∀ A E1 E2 : Matrix (Fin 2) (Fin 2) ℂ,
      (∀ s t : ℂ, s • E1 + t • E2 = 0 → s = 0 ∧ t = 0) →
      A * E1 = E1 * A → A * E2 = E2 * A →
      (∀ X : Matrix (Fin 2) (Fin 2) ℂ, A * X = X * A → ∃ s t : ℂ, s • E1 + t • E2 = X) →
      Module.finrank ℂ (OMA.S_arxiv_2104_00168.centralizer A) = 2 := by
    intro A E1 E2 hli c1 c2 hX
    have hspan : OMA.S_arxiv_2104_00168.centralizer A = Submodule.span ℂ (Set.range ![E1, E2]) := by
      ext X
      rw [mem, Submodule.mem_span_range_iff_exists_fun]
      constructor
      · intro h
        obtain ⟨s, t, hst⟩ := hX X h
        exact ⟨![s, t], by simpa [Fin.sum_univ_two] using hst⟩
      · rintro ⟨c, hc⟩
        rw [← hc, Fin.sum_univ_two]
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.mul_add, Matrix.add_mul,
          Matrix.mul_smul, Matrix.smul_mul, c1, c2]
    rw [hspan, finrank_span_eq_card (LinearIndependent.pair_iff.mpr hli), Fintype.card_fin]
  refine ⟨two _ !![1, 0; 0, 0] !![0, 0; 0, 1] ?_ ?_ ?_ ?_, ?_, two _ !![1, 0; 0, 1] !![0, 1; 0, 0] ?_ ?_ ?_ ?_⟩
  · intro s t h
    exact ⟨by simpa using congrFun (congrFun h 0) 0, by simpa using congrFun (congrFun h 1) 1⟩
  · simp
  · simp
  · intro X h
    have h01 : a * X 0 1 = X 0 1 * b := by
      simpa [Matrix.mul_apply, Fin.sum_univ_two] using congrFun (congrFun h 0) 1
    have h10 : b * X 1 0 = X 1 0 * a := by
      simpa [Matrix.mul_apply, Fin.sum_univ_two] using congrFun (congrFun h 1) 0
    have x01 : X 0 1 = 0 := by
      have : (a - b) * X 0 1 = 0 := by linear_combination h01
      exact (mul_eq_zero.mp this).resolve_left (sub_ne_zero.mpr hab)
    have x10 : X 1 0 = 0 := by
      have : (b - a) * X 1 0 = 0 := by linear_combination h10
      exact (mul_eq_zero.mp this).resolve_left (sub_ne_zero.mpr (Ne.symm hab))
    refine ⟨X 0 0, X 1 1, ?_⟩
    conv_rhs => rw [Matrix.eta_fin_two X]
    rw [x01, x10]
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  · have htop : OMA.S_arxiv_2104_00168.centralizer (a • (1 : Matrix (Fin 2) (Fin 2) ℂ)) = ⊤ := by
      ext X
      rw [mem, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one]
      simp
    rw [htop, finrank_top]
    rw [Module.finrank_matrix, Module.finrank_self, Fintype.card_fin]
  · intro s t h
    exact ⟨by simpa using congrFun (congrFun h 0) 0, by simpa using congrFun (congrFun h 0) 1⟩
  · simp
  · simp
  · intro X h
    have h00 : a * X 0 0 + X 1 0 = X 0 0 * a := by
      simpa [Matrix.mul_apply, Fin.sum_univ_two] using congrFun (congrFun h 0) 0
    have h01 : a * X 0 1 + X 1 1 = X 0 0 + X 0 1 * a := by
      simpa [Matrix.mul_apply, Fin.sum_univ_two] using congrFun (congrFun h 0) 1
    have x10 : X 1 0 = 0 := by linear_combination h00
    have x11 : X 1 1 = X 0 0 := by linear_combination h01
    refine ⟨X 0 0, X 0 1, ?_⟩
    conv_rhs => rw [Matrix.eta_fin_two X]
    rw [x10, x11]
    ext i j
    fin_cases i <;> fin_cases j <;> simp
