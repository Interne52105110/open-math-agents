import OMAStatements.S_mo_247677
import Mathlib

/-!
Check the linear maps coordinate by coordinate. For the two matrices,
reduce the polynomial identities using the quadratic equation for the root.
-/

theorem OMA.solution : type_of% @OMA.S_mo_247677.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro n i j hij z hz s
    have hs (x : Fin n → ℂ) (k : Fin n) : s x k =
        if k = i then z * x j else if k = j then z⁻¹ * x i else x k := rfl
    constructor
    · apply LinearMap.ext
      intro x
      funext k
      change s (s x) k = x k
      by_cases h : k = i
      · subst k
        simp [hs, hij.symm, hz]
      by_cases g : k = j
      · subst k
        simp [hs, hij.symm, hz]
      simp [hs, h, g]
    · intro x
      constructor
      · intro h
        simpa [hs] using (congrFun h i).symm
      · intro h
        funext k
        by_cases e : k = i
        · subst k
          simp [hs, h]
        by_cases g : k = j
        · subst k
          simp [hs, hij.symm, h, hz]
        simp [hs, e, g]
  · intro n i r z hr hz t
    have ht (x : Fin n → ℂ) (k : Fin n) : t x k =
        if k = i then z * x i else x k := rfl
    have hp (m : ℕ) (x : Fin n → ℂ) (k : Fin n) :
        (t ^ m) x k = if k = i then z ^ m * x i else x k := by
      induction m generalizing k with
      | zero => by_cases h : k = i <;> simp [h]
      | succ m ih =>
        rw [pow_succ']
        change t ((t ^ m) x) k = _
        rw [ht]
        by_cases h : k = i
        · subst k
          simp [ih, pow_succ', mul_assoc]
        simp [h, ih]
    constructor
    · apply LinearMap.ext
      intro x
      funext k
      rw [hp, hr]
      by_cases h : k = i <;> simp [h]
    · intro x
      constructor
      · intro h
        have e : z * x i = x i := by simpa [ht] using congrFun h i
        exact (mul_eq_zero.mp (show (z - 1) * x i = 0 by rw [sub_mul, e, one_mul, sub_self])).resolve_left
          (sub_ne_zero.mpr hz)
      · intro h
        funext k
        by_cases e : k = i
        · subst k
          simp [ht, h]
        simp [ht, e]
  · intro w hw s t
    have hn : w ≠ 1 := by
      intro h
      rw [h] at hw
      norm_num at hw
    have fix (x y : ℂ) (h : (w - 1) * (y - 2 * x) = 0) : y = 2 * x :=
      sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_left (sub_ne_zero.mpr hn))
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [pow_succ, sq]
      apply Matrix.ext
      intro i j
      simp only [Matrix.mul_apply, Fin.sum_univ_two]
      fin_cases i <;> fin_cases j <;>
        norm_num [s, Matrix.one_apply]
      grind
    · rw [pow_succ, sq]
      apply Matrix.ext
      intro i j
      simp only [Matrix.mul_apply, Fin.sum_univ_two]
      fin_cases i <;> fin_cases j <;>
        norm_num [t, Matrix.one_apply] <;> grind
    · intro h
      exact hn (by simpa [s] using congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ => M 1 1) h)
    · intro h
      have e := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ => M 0 1) h
      simp [t] at e
      grind
    · apply Matrix.ext
      intro i j
      simp only [Matrix.mul_apply, Fin.sum_univ_two]
      fin_cases i <;> fin_cases j <;>
        norm_num [s, t] <;> grind
    · intro v
      constructor
      · intro h
        have e := congrFun h 1
        simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two] at e
        simp [s] at e
        exact (mul_eq_zero.mp (show (w-1) * v 1 = 0 by linear_combination e)).resolve_left
          (sub_ne_zero.mpr hn)
      · intro h
        funext i
        fin_cases i <;> simp [s, Matrix.mulVec, dotProduct, Fin.sum_univ_two, h]
    · intro v
      constructor
      · intro h
        have e := congrFun h 0
        simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two] at e
        simp [t] at e
        apply fix
        linear_combination -3 * e
      · intro h
        funext i
        fin_cases i <;> simp [t, Matrix.mulVec, dotProduct, Fin.sum_univ_two, h] <;> ring
