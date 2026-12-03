import OMAStatements.S_arxiv_2606_28689
import Mathlib

/-!
Package the Minkowski form as a bilinear map M. Testing T on the null vectors e₀ ± eᵢ gives
T(e₀,eᵢ) = 0 and T(eᵢ,eᵢ) = -T(e₀,e₀); testing on 5e₀ + 3eᵢ + 4eⱼ (i ≠ j) gives T(eᵢ,eⱼ) = 0.
So T and -T(e₀,e₀) • M agree on the standard basis, hence are equal.
-/

open OMA.S_arxiv_2606_28689 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2606_28689.main := by
  intro n _ T hT hnull
  let M : (Fin (n + 1) → ℝ) →ₗ[ℝ] (Fin (n + 1) → ℝ) →ₗ[ℝ] ℝ :=
    LinearMap.mk₂ ℝ (mink n)
      (by
        intro a b c
        simp only [mink, Pi.add_apply, add_mul, Finset.sum_add_distrib]
        ring)
      (by
        intro r a b
        simp only [mink, Pi.smul_apply, smul_eq_mul]
        rw [mul_add, Finset.mul_sum]
        congr 1
        · ring
        · exact Finset.sum_congr rfl fun i _ => by ring)
      (by
        intro a b c
        simp only [mink, Pi.add_apply, mul_add, Finset.sum_add_distrib]
        ring)
      (by
        intro r a b
        simp only [mink, Pi.smul_apply, smul_eq_mul]
        rw [mul_add, Finset.mul_sum]
        congr 1
        · ring
        · exact Finset.sum_congr rfl fun i _ => by ring)
  have hM : ∀ x y, M x y = mink n x y := fun _ _ => rfl
  have hexp : ∀ (B : (Fin (n + 1) → ℝ) →ₗ[ℝ] (Fin (n + 1) → ℝ) →ₗ[ℝ] ℝ) (a b c : ℝ)
      (i j : Fin n),
      B (a • Pi.single 0 1 + b • Pi.single i.succ 1 + c • Pi.single j.succ 1)
        (a • Pi.single 0 1 + b • Pi.single i.succ 1 + c • Pi.single j.succ 1) =
      a * a * B (Pi.single 0 1) (Pi.single 0 1) + a * b * B (Pi.single 0 1) (Pi.single i.succ 1)
      + a * c * B (Pi.single 0 1) (Pi.single j.succ 1)
      + b * a * B (Pi.single i.succ 1) (Pi.single 0 1)
      + b * b * B (Pi.single i.succ 1) (Pi.single i.succ 1)
      + b * c * B (Pi.single i.succ 1) (Pi.single j.succ 1)
      + c * a * B (Pi.single j.succ 1) (Pi.single 0 1)
      + c * b * B (Pi.single j.succ 1) (Pi.single i.succ 1)
      + c * c * B (Pi.single j.succ 1) (Pi.single j.succ 1) := by
    intro B a b c i j
    simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul]
    ring
  have hv0 : ∀ (a b c : ℝ) (i j : Fin n),
      (a • Pi.single 0 1 + b • Pi.single i.succ 1 + c • Pi.single j.succ 1 :
        Fin (n + 1) → ℝ) 0 = a := by
    intro a b c i j
    simp
  have m00 : M (Pi.single 0 1) (Pi.single 0 1) = -1 := by
    rw [hM]
    simp [mink]
  have m0i : ∀ i : Fin n, M (Pi.single 0 1) (Pi.single i.succ 1) = 0 := by
    intro i
    rw [hM]
    simp [mink]
  have mi0 : ∀ i : Fin n, M (Pi.single i.succ 1) (Pi.single 0 1) = 0 := by
    intro i
    rw [hM]
    simp [mink]
  have mij : ∀ i j : Fin n, M (Pi.single i.succ 1) (Pi.single j.succ 1) =
      if i = j then 1 else 0 := by
    intro i j
    rw [hM]
    by_cases h : i = j
    · subst h
      simp [mink, Pi.single_apply]
    · simp [mink, Pi.single_apply, h]
      exact Ne.symm h
  have key : ∀ (a b c : ℝ) (i j : Fin n), 0 < a →
      a * a * (-1) + b * b + c * c + (if i = j then 2 * b * c else 0) = 0 →
      T (a • Pi.single 0 1 + b • Pi.single i.succ 1 + c • Pi.single j.succ 1)
        (a • Pi.single 0 1 + b • Pi.single i.succ 1 + c • Pi.single j.succ 1) = 0 := by
    intro a b c i j ha h
    apply hnull _ (by rw [hv0]; exact ha)
    rw [← hM, hexp, m00, m0i, m0i, mi0, mi0, mij, mij, mij, mij]
    by_cases hij : i = j
    · subst hij
      simp only [if_true] at h ⊢
      linarith
    · simp [hij, Ne.symm hij] at h ⊢
      linarith
  have s1 : ∀ i : Fin n, T (Pi.single 0 1) (Pi.single i.succ 1) = 0 ∧
      T (Pi.single i.succ 1) (Pi.single i.succ 1) = -T (Pi.single 0 1) (Pi.single 0 1) := by
    intro i
    have h1 := key 1 1 0 i i one_pos (by simp)
    have h2 := key 1 (-1) 0 i i one_pos (by simp)
    rw [hexp, hT (Pi.single i.succ 1)] at h1 h2
    constructor <;> linarith
  have s2 : ∀ i j : Fin n, i ≠ j → T (Pi.single i.succ 1) (Pi.single j.succ 1) = 0 := by
    intro i j hij
    have h := key 5 3 4 i j (by norm_num) (by simp [hij]; norm_num)
    rw [hexp, hT (Pi.single i.succ 1) (Pi.single 0 1), hT (Pi.single j.succ 1) (Pi.single 0 1),
      hT (Pi.single j.succ 1) (Pi.single i.succ 1), (s1 i).1, (s1 j).1, (s1 i).2, (s1 j).2] at h
    linarith
  refine ⟨-T (Pi.single 0 1) (Pi.single 0 1), ?_⟩
  have hTM : T = (-T (Pi.single 0 1) (Pi.single 0 1)) • M := by
    apply LinearMap.ext_basis (Pi.basisFun ℝ (Fin (n + 1))) (Pi.basisFun ℝ (Fin (n + 1)))
    intro k l
    simp only [Pi.basisFun_apply, LinearMap.smul_apply, smul_eq_mul]
    induction k using Fin.cases with
    | zero =>
      induction l using Fin.cases with
      | zero => rw [m00]; ring
      | succ j => rw [m0i, (s1 j).1]; ring
    | succ i =>
      induction l using Fin.cases with
      | zero => rw [mi0, hT, (s1 i).1]; ring
      | succ j =>
        rw [mij]
        by_cases hij : i = j
        · subst hij
          rw [if_pos rfl, (s1 i).2]
          ring
        · rw [if_neg hij, s2 i j hij]
          ring
  intro x y
  have h : T x y = ((-T (Pi.single 0 1) (Pi.single 0 1)) • M) x y := by rw [← hTM]
  rw [h, LinearMap.smul_apply, LinearMap.smul_apply, smul_eq_mul, hM]
