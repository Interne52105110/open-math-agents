import OMAStatements.S_mo_452206
import Mathlib

/-!
Part (I): raising the weight of the partition `p` by one raises the coefficient, since the
factorial product of `p` is positive.
Part (II): the base cases have a single antitone vector; the recurrence splits the antitone
vectors according to whether the first entry is maximal (then the tail is again antitone)
or not (then all entries fit in a smaller range).
-/

theorem OMA.solution : type_of% @OMA.S_mo_452206.main := by
  classical
  refine ⟨?_, ?_⟩
  · intro n _ p f
    refine ⟨Function.update f ⟨n, p⟩ (f ⟨n, p⟩ + 1), fun q hq => Function.update_of_ne hq _ _, ?_⟩
    unfold OMA.S_mo_452206.generalCoeff
    have hc : 0 < (p.parts.map Nat.factorial).prod := by
      apply Nat.pos_of_ne_zero
      rw [Ne, Multiset.prod_eq_zero_iff]
      simp [Nat.factorial_ne_zero]
    apply Finset.sum_lt_sum
    · intro q _
      by_cases h : q = p
      · subst h
        rw [Function.update_self]
        exact Nat.mul_le_mul_right _ (Nat.le_succ _)
      · rw [Function.update_of_ne (fun h' => h (sigma_mk_injective h'))]
    · refine ⟨p, Finset.mem_univ _, ?_⟩
      rw [Function.update_self, add_mul, one_mul]
      linarith
  · intro R _ a
    refine ⟨?_, ?_, ?_⟩
    · intro M
      unfold OMA.S_mo_452206.bounded
      rw [Finset.filter_true_of_mem (fun u _ => by intro i; exact i.elim0)]
      simp
    · intro L
      unfold OMA.S_mo_452206.bounded
      rw [Finset.filter_true_of_mem
        (fun u _ => by
          intro i j _
          rw [Fin.le_def]
          have := (u j).isLt
          omega)]
      simp [OMA.S_mo_452206.partWeight]
    · intro L M
      unfold OMA.S_mo_452206.bounded
      rw [← Finset.sum_filter_add_sum_filter_not _ (fun u => u 0 = Fin.last (M + 1)), add_comm,
        Finset.mul_sum]
      congr 1
      · symm
        apply Finset.sum_nbij' (fun w i => (w i).castSucc)
          (fun u i => (⟨min (u i).val M, by omega⟩ : Fin (M + 1)))
        · intro w hw
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw ⊢
          refine ⟨fun i j hij => Fin.castSucc_le_castSucc_iff.mpr (hw hij), ?_⟩
          exact Fin.castSucc_ne_last _
        · intro u hu
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢
          intro i j hij
          have := hu.1 hij
          rw [Fin.le_def] at this ⊢
          simp only
          omega
        · intro w _
          funext i
          apply Fin.ext
          simp only [Fin.val_castSucc]
          have := (w i).isLt
          omega
        · intro u hu
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu
          funext i
          apply Fin.ext
          simp only [Fin.val_castSucc]
          have h1 : u i ≤ u 0 := hu.1 (Fin.zero_le i)
          have h0 : (u 0).val ≠ M + 1 := fun h => hu.2 (Fin.ext (by simpa using h))
          rw [Fin.le_def] at h1
          have := (u 0).isLt
          omega
        · intro w _
          simp only [Fin.val_castSucc]
      · symm
        apply Finset.sum_nbij'
          (fun w => (Fin.cons (Fin.last (M + 1)) w : Fin (L + 1) → Fin (M + 1 + 1)))
          (fun u => Fin.tail u)
        · intro w hw
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw ⊢
          refine ⟨?_, by simp⟩
          intro i j hij
          induction j using Fin.cases with
          | zero =>
            rw [nonpos_iff_eq_zero.mp hij]
          | succ j =>
            induction i using Fin.cases with
            | zero =>
              simp only [Fin.cons_zero]
              exact Fin.le_last _
            | succ i =>
              simp only [Fin.cons_succ]
              exact hw (Fin.succ_le_succ_iff.mp hij)
        · intro u hu
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢
          intro i j hij
          exact hu.1 (Fin.succ_le_succ_iff.mpr hij)
        · intro w _
          exact Fin.tail_cons _ _
        · intro u hu
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu
          rw [← hu.2]
          exact Fin.cons_self_tail u
        · intro w _
          rw [Polynomial.monomial_mul_monomial, Fin.sum_univ_succ, Fin.prod_univ_succ]
          simp only [Fin.cons_zero, Fin.cons_succ, Fin.val_last, Fin.val_zero, Fin.val_succ]
          rfl
