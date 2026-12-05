import OMAStatements.S_mo_451450
import Mathlib

/-!
If A Aᵀ = 1 then each row has squared norm 1, so every entry satisfies a^2 ≤ 1, i.e. lies in
[-1, 1]. Hence the set is contained in the finite product of the finite intervals [-1, 1].
-/

theorem OMA.solution : type_of% @OMA.S_mo_451450.main := by
  intro n
  have hfin : (Set.pi Set.univ (fun _ : Fin n => Set.pi Set.univ
      (fun _ : Fin n => Set.Icc (-1 : ℤ) 1)) : Set (Matrix (Fin n) (Fin n) ℤ)).Finite :=
    Set.Finite.pi (fun _ => Set.Finite.pi (fun _ => Set.finite_Icc (-1 : ℤ) 1))
  refine hfin.subset ?_
  rintro (A : Matrix (Fin n) (Fin n) ℤ) ⟨h, -⟩
  show ∀ i ∈ Set.univ, ∀ j ∈ Set.univ, (-1 : ℤ) ≤ A i j ∧ A i j ≤ 1
  intro i _ j _
  have e := congrFun (congrFun h i) i
  rw [Matrix.mul_apply, Matrix.one_apply_eq] at e
  simp only [Matrix.transpose_apply] at e
  have hle : A i j * A i j ≤ 1 := by
    rw [← e]
    exact Finset.single_le_sum (fun k _ => mul_self_nonneg (A i k)) (Finset.mem_univ j)
  constructor <;> nlinarith
