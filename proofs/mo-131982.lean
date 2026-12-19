import OMAStatements.S_mo_131982
import Mathlib

/-!
Induct on partial sums before the closing edge. The final edge cancels the endpoint difference.
-/

open OMA.S_mo_131982 in
theorem OMA.solution : type_of% @OMA.S_mo_131982.main := by
  intro K _ D hz ha hdd n a b
  have sub (x y : K) : D (x-y) = D x - D y := by
    have h := ha (x-y) y
    have e : x-y+y = x := by grind
    rw [e] at h
    grind
  have aux (i : ℕ) (hi : i ≤ n) :
      D (total b i) + total (dEdge D n a b) i = a i-a 0 := by
    induction i with
    | zero => rw [total,total,hz]; grind
    | succ i ih =>
      have := ih (by omega)
      rw [total,total,ha,dEdge,edge,if_neg (by omega : i ≠ n)]
      grind
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · intro i
    simp only [dEdge,edge,sub,hdd]
    split <;> rw [sub] <;> grind
  · intro c
    have h (i : ℕ) (hi : i ≤ n) : total (incl n c) i = 0 := by
      induction i with
      | zero => rfl
      | succ i ih =>
        rw [total,ih (by omega),incl,if_neg (by omega : i ≠ n)]
        grind
    rw [total,h n le_rfl,incl,if_pos rfl]
    grind
  · have := aux n le_rfl
    rw [total,total,ha,dEdge,edge,if_pos rfl]
    grind
  · intro x c i
    unfold dEdge edge incl
    split <;> grind
  · intro i hi
    refine ⟨aux i hi,?_⟩
    unfold edge incl
    split
    · subst i
      rw [total,total]
      grind
    · rw [total]
      grind
  · intro A d f g
    simp only [Prod.mk.injEq,forall_and]
    grind
