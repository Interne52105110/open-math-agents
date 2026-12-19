import OMAStatements.S_mo_121879
import Mathlib

/-!
The idempotent equations give a positive definite obstruction to nonzero off-diagonal entries. The quadratic relation makes the line invariant.
-/

open OMA.S_mo_121879 in
theorem OMA.solution : type_of% @OMA.S_mo_121879.main := by
  refine ⟨?_,?_,?_⟩
  · intro p
    simp only [M, Prod.ext_iff]
    constructor <;> ring
  · intro a b c d hb _ hd _ ha _ hc _
    have hz : c * (a+d-1) = 0 := by linarith
    have e : c = 0 := by
      rcases mul_eq_zero.mp hz with h|h
      · exact h
      · rw [hb] at ha
        have he : c = 2*a-1 := by linarith
        rw [he] at ha
        nlinarith [sq_nonneg (2*a-1)]
    subst c
    simp at hb hd
    subst b d
    have eq : a*(a-1) = 0 := by linarith
    rcases mul_eq_zero.mp eq with h|h
    · exact Or.inl ⟨h,rfl,rfl,h⟩
    · exact Or.inr ⟨sub_eq_zero.mp h,rfl,rfl,sub_eq_zero.mp h⟩
  · intro F V _ _ _ _ z hz
    obtain ⟨v,hv⟩ := exists_ne (0 : V)
    refine ⟨⟨(v,-(z • v)),rfl,fun h => hv (congrArg Prod.fst h)⟩,
      ⟨(0,v),by simp [line,hv]⟩,?_,?_,?_⟩
    · intro p q hp hq
      unfold line at *
      simp [hp,hq,smul_add,add_comm]
    · intro r p hp
      unfold line at *
      simp [hp,smul_comm r z]
    · intro T n p hp
      induction n with
      | zero =>
        unfold line at *
        simp [hp]
      | succ n ih =>
        rw [Function.iterate_succ_apply']
        unfold line at ih ⊢
        simp only [M,ih,neg_neg,smul_smul]
        have e : -(z*z) = 1+z := by linear_combination -hz
        rw [sub_neg_eq_add,← neg_smul,e,add_smul,one_smul]
