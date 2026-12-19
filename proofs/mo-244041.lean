import OMAStatements.S_mo_244041
import Mathlib

/-!
Split the plane along the rays. Pairing with the second coordinate
fixes the missing intersection, while the weak data stay constant.
-/

open OMA.S_mo_244041 in
theorem OMA.solution : type_of% @OMA.S_mo_244041.main := by
  have hw (k : ℤ) : weakData k = ({(0,0)},1) := by
    unfold weakData
    congr 1
    ext ⟨x,y⟩
    constructor
    · intro h
      have a := h 0 (by decide)
      have b := h 3 (by decide)
      simp [pair, ray] at a b
      simp [a,b]
    · intro h
      simp at h
      simp [pair, h]
  have hj (k : ℤ) (J : Fin 4 → ℤ) : intersects k J ↔ J = ![1,-k,1,0] := by
    constructor
    · rintro ⟨a,b,c,h⟩
      specialize h (0,1)
      simp [Fin.sum_univ_succ, pair, ray, b, c] at h
      funext i
      fin_cases i <;> simp [a,b,c]
      omega
    · rintro rfl
      refine ⟨rfl,rfl,rfl,fun m => ?_⟩
      simp [Fin.sum_univ_succ, pair, ray]
  constructor
  · intro k
    refine ⟨?_, ?_, hw k, hj k, ?_⟩
    · intro i
      fin_cases i
      · change (1:ℤ)*1-0*0 = 1
        decide
      · change (0:ℤ)*k-1*(-1) = 1
        ring
      · change (-1:ℤ)*(-1)-k*0 = 1
        ring
      · change (0:ℤ)*0-(-1)*1 = 1
        decide
    · intro x y
      by_cases hx : 0 ≤ x
      · by_cases hy : 0 ≤ y
        · exact ⟨0,x,y,hx,hy,by norm_num [ray, Fin.reduceAdd, Matrix.cons_val],by norm_num [ray, Fin.reduceAdd, Matrix.cons_val]⟩
        · refine ⟨3,-y,x,by linarith,hx,?_,?_⟩
          · change x = -y * ((0:ℤ):ℝ) + x * ((1:ℤ):ℝ)
            simp
          · change y = -y * ((-1:ℤ):ℝ) + x * ((0:ℤ):ℝ)
            simp
      · by_cases hy : 0 ≤ y+x*k
        · refine ⟨1,y+x*k,-x,hy,by linarith,?_,?_⟩
          · change x = (y+x*k) * ((0:ℤ):ℝ) + -x * ((-1:ℤ):ℝ)
            simp
          · change y = (y+x*k) * ((1:ℤ):ℝ) + -x * k
            push_cast
            ring
        · refine ⟨2,-x,-(y+x*k),by linarith,by linarith,?_,?_⟩
          · change x = -x * ((-1:ℤ):ℝ) + -(y+x*k) * ((0:ℤ):ℝ)
            simp
          · change y = -x * k + -(y+x*k) * ((-1:ℤ):ℝ)
            push_cast
            ring
    · intro J h hk n m
      rw [(hj k J).mp h]
      change -k ≠ _
      exact ne_of_lt (lt_of_lt_of_le (neg_neg_of_pos hk) (by positivity))
  · rintro ⟨f,h⟩
    have a := h 1 (by decide) _ ((hj 1 _).mpr rfl)
    have b := h 2 (by decide) _ ((hj 2 _).mpr rfl)
    rw [hw] at a b
    norm_num at a b
    omega
