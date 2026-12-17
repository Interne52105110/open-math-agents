import OMAStatements.S_mo_270481
import Mathlib

/-!
The two polynomial degrees differ modulo p, so each exceptional set is finite.
Avoid finite unions in K and use the indeterminate in the rational function field.
-/

open OMA.S_mo_270481 Polynomial in
theorem OMA.solution : type_of% @OMA.S_mo_270481.main := by
  intro K _ _ p hp _
  have fin (A B : K[X]) : {x : K | B.eval (x^p) ≠ 0 ∧
      A.eval (x^p) = x * B.eval (x^p)}.Finite := by
    by_cases h : B.comp (X ^ p) = 0
    · have e (x : K) : B.eval (x^p) = 0 := by
        simpa [eval_comp] using congrArg (eval x) h
      simp [e]
    have hn : A.comp (X ^ p) - X * B.comp (X ^ p) ≠ 0 := by
      intro he
      have hd := congrArg natDegree (sub_eq_zero.mp he)
      rw [natDegree_X_mul h, natDegree_comp, natDegree_comp, natDegree_X_pow] at hd
      have dvd : p ∣ 1 := (Nat.dvd_add_right (dvd_mul_left p B.natDegree)).mp
        (hd ▸ (dvd_mul_left p A.natDegree))
      exact hp.out.not_dvd_one dvd
    apply (finite_setOfPred_isRoot hn).subset
    intro x hx
    simp [IsRoot, eval_comp, hx.2]
  refine ⟨⟨⟨(frobenius K p).injective, fun x => IsAlgClosed.exists_pow_nat_eq x hp.out.pos⟩,
    fin, ?_⟩, ?_⟩
  · intro n A B
    obtain ⟨x, hx⟩ := (Set.finite_iUnion (fun i => fin (A i) (B i))).exists_notMem
    refine ⟨x, fun i => or_iff_not_imp_left.mpr fun h e => ?_⟩
    exact hx (Set.mem_iUnion.mpr ⟨i, h, e⟩)
  · intro _
    obtain ⟨c, hc⟩ := exists_surjective_nat K
    refine ⟨c, fun a => (hc (a 0)).imp fun _ h => h.symm, ?_, ?_⟩
    · intro s
      obtain ⟨x, hx⟩ := (s.finite_toSet.image c).exists_notMem
      exact ⟨fun _ => x, fun i hi e => hx ⟨i, hi, e.symm⟩⟩
    · refine ⟨fun _ => RatFunc.X, fun i e => ?_⟩
      have h : (X : K[X]) = C (c i) := by
        apply RatFunc.algebraMap_injective K
        rw [RatFunc.algebraMap_X, RatFunc.algebraMap_C]
        exact e
      exact X_ne_C _ h
