import OMAStatements.S_mo_366918
import Mathlib

/-!
The staircase term indexed by the two identity permutations has coefficient one.
Every term of a pair alternant has the same shifted weight by reindexing.
The remaining identity cancels a successor factorial at the updated coordinate.
-/

open OMA.S_mo_366918 in
theorem OMA.solution : type_of% @OMA.S_mo_366918.main := by
  intro d
  let s : Fin d → ℕ := fun j => (Fin.rev j).val
  have inj : Function.Injective s := by
    intro x y h
    have e : Fin.rev x = Fin.rev y := Fin.ext h
    simpa using congrArg Fin.rev e
  have left (e : Fin d → ℕ) (σ τ : Equiv.Perm (Fin d)) (j : Fin d) :
      pairExponent e σ τ (Sum.inl j) = e (σ j) := by
    simp [pairExponent]
  have unique (σ τ : Equiv.Perm (Fin d))
      (h : pairExponent s σ τ = pairExponent s 1 1) : σ = 1 ∧ τ = 1 := by
    constructor
    · ext j
      apply congrArg Fin.val
      apply inj
      simpa only [left] using congrArg (fun f : Exponents d => f (Sum.inl j)) h
    · apply Equiv.ext
      intro j
      apply inj
      simpa [pairExponent] using congrArg (fun f : Exponents d => f (Sum.inr j)) h
  constructor
  · have c : MvPolynomial.coeff (pairExponent s 1 1) (pairAlternant s) = 1 := by
      unfold pairAlternant
      rw [MvPolynomial.coeff_sum, Finset.sum_eq_single 1]
      · rw [MvPolynomial.coeff_sum, Finset.sum_eq_single 1]
        · simp
        · intro τ _ ht
          rw [MvPolynomial.coeff_monomial, if_neg (fun h => ht (unique 1 τ h).2)]
        · simp
      · intro σ _ hs
        rw [MvPolynomial.coeff_sum]
        apply Finset.sum_eq_zero
        intro τ _
        rw [MvPolynomial.coeff_monomial, if_neg (fun h => hs (unique σ τ h).1)]
      · simp
    intro h
    change pairAlternant s = 0 at h
    rw [h, MvPolynomial.coeff_zero] at c
    exact zero_ne_one c
  intro m r a i
  have eig (e : Fin d → ℕ) (k : ℕ) :
      cutAndJoin k (pairAlternant e) = shiftedWeight k e • pairAlternant e := by
    unfold pairAlternant
    rw [map_sum, Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro σ _
    rw [map_sum, Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro τ _
    have w : shiftedWeight k (fun j => pairExponent e σ τ (Sum.inl j)) =
        shiftedWeight k e := by
      simp only [shiftedWeight, left]
      rw [Equiv.sum_comp σ (fun j => ((e j : ℚ) - d + 1 / 2) ^ k)]
    generalize ((Equiv.Perm.sign σ : ℤ) * (Equiv.Perm.sign τ : ℤ) : ℚ) = b
    unfold cutAndJoin
    rw [LinearMap.comp_apply]
    change Finsupp.lsum ℚ _ (Finsupp.single (pairExponent e σ τ) b) = _
    rw [Finsupp.lsum_single, LinearMap.smul_apply, w]
  have prod (v : Fin m → ℚ) :
      ((a i : ℚ) + 1) * (∏ j, v j ^ Function.update a i (a i + 1) j /
        ((Function.update a i (a i + 1) j).factorial : ℚ)) =
      (∏ j, v j ^ a j / ((a j).factorial : ℚ)) * v i := by
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i),
      ← Finset.mul_prod_erase _ (fun j => v j ^ a j / ((a j).factorial : ℚ)) (Finset.mem_univ i)]
    have rest : (∏ j ∈ Finset.univ.erase i, v j ^ Function.update a i (a i + 1) j /
        ((Function.update a i (a i + 1) j).factorial : ℚ)) =
        ∏ j ∈ Finset.univ.erase i, v j ^ a j / ((a j).factorial : ℚ) := by
      apply Finset.prod_congr rfl
      intro j hj
      rw [Function.update_of_ne (Finset.mem_erase.mp hj).1]
    rw [rest, Function.update_self, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add,
      Nat.cast_one, pow_succ]
    field_simp
  have h : ((a i : ℚ) + 1) • seriesNumerator d r (Function.update a i (a i + 1)) =
      cutAndJoin (r i + 1) (seriesNumerator d r a) := by
    unfold seriesNumerator
    rw [Finset.smul_sum, map_sum]
    apply Finset.sum_congr rfl
    intro lam _
    rw [map_smul, eig, smul_smul, smul_smul, prod (fun j => completedCycleValue (r j + 1) lam)]
    rfl
  rw [← h]
  unfold divideStaircases
  rw [← smul_div_assoc]
  apply congrArg (fun x : FractionRing (Poly d) =>
    x / algebraMap (Poly d) (FractionRing (Poly d)) (staircaseDenominator d))
  let q : ℚ := (a i : ℚ) + 1
  let P := seriesNumerator d r (Function.update a i (a i + 1))
  let f := algebraMap (Poly d) (FractionRing (Poly d))
  calc
    q • f P = (q • (1 : Poly d)) • f P := by rw [smul_assoc, one_smul]
    _ = f (q • P) := by
      rw [Algebra.smul_def (q • (1 : Poly d))]
      change f (q • (1 : Poly d)) * f P = _
      rw [← map_mul, smul_mul_assoc, one_mul]
