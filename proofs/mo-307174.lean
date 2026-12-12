import OMAStatements.S_mo_307174
import Mathlib

/-!
A shear fixes Y and translates X by Y. Every eigenform must vanish on
the pair Y,Y, whereas the square of the upper right coordinate does not.
-/

open Matrix in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_307174.main) := by
  rintro ⟨n,Q,_,add,_,eig,span⟩
  let g : Matrix (Fin 3) (Fin 3) ℂ := !![1,-1,0; 0,1,0; 0,0,1]
  let b : Matrix (Fin 3) (Fin 3) ℂ := !![1,1,0; 0,1,0; 0,0,1]
  let X : Matrix (Fin 3) (Fin 3) ℂ := !![0,0,0; 0,0,1; 0,0,0]
  let Y : Matrix (Fin 3) (Fin 3) ℂ := !![0,0,1; 0,0,0; 0,0,0]
  have hg : ∀ i j, j < i → g i j = 0 := by
    intro i j
    fin_cases i <;> fin_cases j <;> norm_num [g]
  have hx : ∀ i j, j ≤ i → X i j = 0 := by
    intro i j
    fin_cases i <;> fin_cases j <;> norm_num [X]
    decide
  have hy : ∀ i j, j ≤ i → Y i j = 0 := by
    intro i j
    fin_cases i <;> fin_cases j <;> norm_num [Y]
  have gb : g * b = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [g,b,mul_apply,Fin.sum_univ_succ,one_apply]
  have bx : b * X * g = X + Y := by
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [g,b,X,Y,mul_apply,Fin.sum_univ_succ]
  have byy : b * Y * g = Y := by
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [g,b,Y,mul_apply,Fin.sum_univ_succ]
  have vanish (k : Fin n) : Q k Y Y = 0 := by
    obtain ⟨l,h⟩ := eig k g b (by
      rw [det_fin_three]
      change (1 : ℂ)*1*1 - 1*0*0 - (-1)*0*1 + (-1)*0*0 + 0*0*0 - 0*1*0 = 1
      norm_num) hg gb (by
        ext i j
        fin_cases i <;> fin_cases j <;> norm_num [g,b,mul_apply,Fin.sum_univ_succ,one_apply])
    have u := h X Y hx hy
    have v := h Y Y hy hy
    rw [bx,byy,add] at u
    rw [byy] at v
    by_contra hn
    have hl : l = 1 := mul_right_cancel₀ hn (v.symm.trans (one_mul _).symm)
    rw [hl,one_mul] at u
    exact hn (add_eq_left.mp u)
  obtain ⟨c,h⟩ := span (fun U V => U 0 2 * V 0 2) (fun _ _ => mul_comm _ _)
    (by intros; simp [add_mul]) (by intros; simp [mul_assoc])
  have e := h Y Y hy hy
  simp only [vanish, mul_zero, Finset.sum_const_zero] at e
  change (1 : ℂ) * 1 = 0 at e
  norm_num at e
