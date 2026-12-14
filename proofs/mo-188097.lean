import OMAStatements.S_mo_188097
import Mathlib

/-!
Separate one variable to differentiate the power twice. Apply successive coordinate
dilations minus scalar multiples of the identity to isolate each coefficient.
-/

open OMA.S_mo_188097 in
theorem OMA.solution : type_of% @OMA.S_mo_188097.main := by
  intro g s w hs
  have splitFn (b : Fin g → Bool) (j : Fin g) (y : Fin g → ℝ) :
      ∃ C : ℝ, (∀ t : ℝ, eigenFn s w b (Function.update y j t) =
        C * t ^ eigenExp s w b j) ∧ eigenFn s w b y = C * y j ^ eigenExp s w b j := by
    refine ⟨∏ i ∈ Finset.univ.erase j, y i ^ eigenExp s w b i, ?_,
      (Finset.prod_erase_mul _ _ (Finset.mem_univ j)).symm⟩
    intro t
    unfold eigenFn
    rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ j), Function.update_self]
    congr 1
    apply Finset.prod_congr rfl
    intro i hi
    rw [Function.update_of_ne (Finset.mem_erase.mp hi).1]
  constructor
  · intro b j y hy
    obtain ⟨C, hC, hY⟩ := splitFn b j y
    rw [funext hC, hY]
    simp only [deriv_const_mul_field', Real.deriv_rpow_const']
    have hpow (r : ℝ) : (y j) ^ 2 * (y j) ^ (r - 1 - 1) = (y j) ^ r := by
      rw [← Real.rpow_natCast, ← Real.rpow_add (hy j)]
      congr 1
      norm_num
      ring
    rw [← hpow (eigenExp s w b j)]
    unfold eigenExp
    split <;> ring
  · intro c hc a
    let d := fun (b : Fin g → Bool) (j : Fin g) =>
      (2 : ℝ) ^ eigenExp s w b j - (2 : ℝ) ^ (1 - eigenExp s w a j)
    have elim (S : Finset (Fin g)) (y : Fin g → ℝ) (hy : ∀ i, 0 < y i) :
        ∑ b, c b * (∏ j ∈ S, d b j) * eigenFn s w b y = 0 := by
      induction S using Finset.induction_on generalizing y with
      | empty => simpa using hc y hy
      | @insert j S hj ih =>
        have hp : ∀ i, 0 < Function.update y j (2 * y j) i := by
          intro i
          by_cases h : i = j
          · subst i
            rw [Function.update_self]
            exact mul_pos (by norm_num) (hy j)
          rw [Function.update_of_ne h]
          exact hy i
        have h := congrArg₂ (fun x z : ℝ => x - (2 : ℝ) ^ (1 - eigenExp s w a j) * z)
          (ih _ hp) (ih y hy)
        rw [mul_zero, sub_zero, Finset.mul_sum, ← Finset.sum_sub_distrib] at h
        refine Eq.trans (Finset.sum_congr rfl ?_) h
        intro b _
        obtain ⟨C, hC, hY⟩ := splitFn b j y
        rw [Finset.prod_insert hj, hC, hY, Real.mul_rpow (by norm_num) (hy j).le]
        unfold d
        ring
    have H := elim Finset.univ (fun _ => 1) (fun _ => one_pos)
    rw [Finset.sum_eq_single a] at H
    · have hprod : (∏ j, d a j) ≠ 0 := by
        apply Finset.prod_ne_zero_iff.mpr
        intro j _
        apply sub_ne_zero.mpr
        apply (Real.strictMono_rpow_of_base_gt_one (show (1 : ℝ) < 2 by norm_num)).injective.ne
        unfold eigenExp
        split <;> intro he <;> apply hs j <;> linarith
      simp [eigenFn, hprod] at H
      exact H
    · intro b _ hba
      obtain ⟨j, hj⟩ := Function.ne_iff.mp hba
      have hz : d b j = 0 := by
        unfold d eigenExp
        generalize b j = u at hj ⊢
        generalize a j = v at hj ⊢
        cases u <;> cases v <;> simp at hj ⊢
      rw [Finset.prod_eq_zero (Finset.mem_univ j) hz, mul_zero, zero_mul]
    · simp
