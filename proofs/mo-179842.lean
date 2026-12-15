import OMAStatements.S_mo_179842
import Mathlib

/-!
For a double root every eigenvector lies on the same line. Distinct roots give an explicit basis.
The integer obstruction follows by taking the prime exponent on each side.
-/

open OMA.S_mo_179842 in
theorem OMA.solution : type_of% @OMA.S_mo_179842.main := by
  refine ⟨?_,?_,?_,?_⟩
  · rintro K _ _ _ a b rfl rfl
    constructor
    · intro h heq
      subst b
      revert h
      rintro ⟨P,Q,u,v,hp,_,hd⟩
      have assoc (A B C : Fin 2 → Fin 2 → K) :
          matMul A (matMul B C) = matMul (matMul A B) C := by
        funext i j
        simp only [matMul]
        ring
      have e := congrArg (matMul P) hd
      rw [assoc,hp] at e
      have col (x y r : K) (h : (a+a)*x+y=x*r) (k : -(a*a*x)=y*r) : y = -a*x := by
        have hz : (y+a*x)^2 = 0 := by linear_combination y*h - x*k
        linear_combination sq_eq_zero_iff.mp hz
      have e₀ := congrFun (congrFun e 0) 0
      have e₁ := congrFun (congrFun e 1) 0
      have e₂ := congrFun (congrFun e 0) 1
      have e₃ := congrFun (congrFun e 1) 1
      norm_num [matMul,matId,upMatrix,matDiag] at e₀ e₁ e₂ e₃
      have h₀ := col (P 0 0) (P 1 0) u e₀ e₁
      have h₁ := col (P 0 1) (P 1 1) v e₂ e₃
      have f := congrFun (congrFun hp 0) 1
      have g := congrFun (congrFun hp 1) 1
      norm_num [matMul,matId,h₀,h₁] at f g
      apply one_ne_zero (α := K)
      linear_combination -g - a*f
    · intro h
      have hn := sub_ne_zero.mpr h
      refine ⟨![![1,1],![-b,-a]],
        ![![a/(a-b),1/(a-b)],![-b/(a-b),-1/(a-b)]],a,b,?_,?_,?_⟩ <;>
        funext i j <;> fin_cases i <;> fin_cases j <;>
        norm_num [matMul,matId,matDiag,upMatrix] <;> field_simp <;> ring
  · intro K _ a
    constructor
    · intro h
      have e := congrFun (congrFun h 0) 1
      norm_num [upMatrix,matDiag] at e
    · funext i j
      fin_cases i <;> fin_cases j <;> norm_num [matMul,upMatrix,matDiag]
      ring
  · intro p m a hp hm he
    have prime : p.Prime := Nat.prime_def.mpr hp
    have eq : a.natAbs ^ 2 = 2^2 * p^(2*m-1) := by
      have h := congrArg Int.natAbs he
      simpa [sq,Int.natAbs_mul] using h
    have hpos := prime.pos
    have h := congrArg (fun n : ℕ => n.factorization p) eq
    rw [Nat.factorization_mul (by decide) (by positivity), Finsupp.add_apply,
      Nat.factorization_pow_self prime,Nat.factorization_pow,Nat.factorization_pow,
      Finsupp.smul_apply,Finsupp.smul_apply,smul_eq_mul,smul_eq_mul] at h
    omega
  · intro K _ p m
    rw [two_mul,pow_add]
    generalize p ^ m = a
    rintro ⟨P,Q,u,v,hp,_,hd⟩
    have assoc (A B C : Fin 2 → Fin 2 → K) :
        matMul A (matMul B C) = matMul (matMul A B) C := by
      funext i j
      simp only [matMul]
      ring
    have e := congrArg (matMul P) hd
    rw [assoc,hp] at e
    have col (x y r : K) (h : (a+a)*x+y=x*r) (k : -(a*a*x)=y*r) : y = -a*x := by
      have hz : (y+a*x)^2 = 0 := by linear_combination y*h - x*k
      linear_combination sq_eq_zero_iff.mp hz
    have e₀ := congrFun (congrFun e 0) 0
    have e₁ := congrFun (congrFun e 1) 0
    have e₂ := congrFun (congrFun e 0) 1
    have e₃ := congrFun (congrFun e 1) 1
    norm_num [matMul,matId,upMatrix,matDiag] at e₀ e₁ e₂ e₃
    have h₀ := col (P 0 0) (P 1 0) u e₀ e₁
    have h₁ := col (P 0 1) (P 1 1) v e₂ e₃
    have f := congrFun (congrFun hp 0) 1
    have g := congrFun (congrFun hp 1) 1
    norm_num [matMul,matId,h₀,h₁] at f g
    apply one_ne_zero (α := K)
    linear_combination -g - a*f
