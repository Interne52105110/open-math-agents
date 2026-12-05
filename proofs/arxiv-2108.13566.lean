import OMAStatements.S_arxiv_2108_13566
import Mathlib

/-!
`coarsen` is right contraction by the weight `d`. Part 1 is `contractRight_contractRight`.
Part 2: induction on the degree, writing `P^(k+2) = P^(k+1) * P` and using
`(b * ι v)⌊d = d v • b - b⌊d * ι v`. Part 3: with `v` the first basis vector, `d v = 1`,
so `y = x * ι v` lies in degree `k + 1` and contracts to `x` when `x⌊d = 0`.
-/

open OMA.S_arxiv_2108_13566 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2108_13566.main := by
  intro n hn
  have hP : ∀ j, chainDegree n j =
      (LinearMap.range (ExteriorAlgebra.ι ℤ : (Fin n → ℤ) →ₗ[ℤ] ExteriorAlgebra ℤ (Fin n → ℤ))) ^ j :=
    fun _ => rfl
  have hmul : ∀ (b : CutChains n) (v : Fin n → ℤ),
      coarsen n (b * ExteriorAlgebra.ι ℤ v) = cutWeight n v • b - coarsen n b * ExteriorAlgebra.ι ℤ v :=
    fun b v => CliffordAlgebra.contractRight_mul_ι _ v b
  have hι : ∀ v : Fin n → ℤ, coarsen n (ExteriorAlgebra.ι ℤ v) = algebraMap ℤ _ (cutWeight n v) :=
    fun v => CliffordAlgebra.contractRight_ι _ _ v
  refine ⟨fun x => CliffordAlgebra.contractRight_contractRight _ x, ?_, ?_⟩
  · intro k
    induction k with
    | zero =>
      intro x hx
      rw [hP, zero_add, pow_one] at hx
      rw [hP, pow_zero]
      obtain ⟨v, rfl⟩ := hx
      rw [hι]
      exact Submodule.algebraMap_mem _
    | succ k ih =>
      intro x hx
      rw [hP, pow_succ] at hx
      refine Submodule.mul_induction_on hx ?_ ?_
      · rintro m hm _ ⟨v, rfl⟩
        rw [hmul]
        refine Submodule.sub_mem _ (Submodule.smul_mem _ _ hm) ?_
        rw [hP, pow_succ]
        exact Submodule.mul_mem_mul (ih m hm) (LinearMap.mem_range_self _ v)
      · intro a b ha hb
        rw [map_add]
        exact Submodule.add_mem _ ha hb
  · intro k x hx h0
    let j : Fin n := ⟨0, hn⟩
    have hd : cutWeight n (Pi.single j (1 : ℤ) : Fin n → ℤ) = 1 := by simp [cutWeight]
    refine ⟨x * ExteriorAlgebra.ι ℤ (Pi.single j (1 : ℤ) : Fin n → ℤ), ?_, ?_⟩
    · rw [hP, pow_succ]
      rw [hP] at hx
      exact Submodule.mul_mem_mul hx (LinearMap.mem_range_self _ _)
    · rw [hmul, h0, hd, one_smul, zero_mul, sub_zero]
