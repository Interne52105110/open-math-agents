import OMAStatements.S_mo_234254
import Mathlib

/-!
Use a coordinate and its square to obstruct intermediate scaling. The other squares kill six more coordinates. High powers of the vanishing coordinate pad two equations cutting out the swapped pair.
-/

open OMA.S_mo_234254 MvPolynomial in
theorem OMA.solution : type_of% @OMA.S_mo_234254.main := by
  let j (i : Fin 7) : Fin 9 := ⟨i.val + 2, by omega⟩
  let F : System := fun e => match e with
    | .linear => X 2
    | .quadratic i => X (j i) ^ 2
    | .cubic _ => X 2 ^ 3 + (X 0 + X 1 - 1)
    | .quartic _ => X 2 ^ 4 + (X 0 ^ 2 - X 0)
  let p : Point := fun i => if i = 0 then 1 else 0
  let q := p ∘ Equiv.swap (0 : Fin 9) 1
  refine ⟨F, p, ?_, ?_, ?_, ?_⟩
  · intro e
    cases e with
    | linear => exact totalDegree_X _
    | quadratic i => exact totalDegree_X_pow _ _
    | cubic i =>
      change totalDegree (X 2 ^ 3 + (X 0 + X 1 - 1) : MvPolynomial (Fin 9) ℂ) = 3
      rw [totalDegree_add_eq_left_of_totalDegree_lt, totalDegree_X_pow]
      apply lt_of_le_of_lt (totalDegree_sub _ _)
      rw [totalDegree_X_pow, totalDegree_one, Nat.max_zero]
      apply lt_of_le_of_lt (totalDegree_add _ _)
      simp
    | quartic i =>
      change totalDegree (X 2 ^ 4 + (X 0 ^ 2 - X 0) : MvPolynomial (Fin 9) ℂ) = 4
      rw [totalDegree_add_eq_left_of_totalDegree_lt, totalDegree_X_pow]
      apply lt_of_le_of_lt (totalDegree_sub _ _)
      rw [totalDegree_X_pow, totalDegree_X_pow, totalDegree_X]
      decide
  · intro h
    have := congrFun h 0
    simp [p] at this
  · ext x
    constructor
    · intro hx
      have hj (i : Fin 7) : x (j i) = 0 := by
        have h := hx (.quadratic i)
        simpa [F] using h
      have h2 : x 2 = 0 := hj 0
      have h3 := hx (.cubic 0)
      have h4 := hx (.quartic 0)
      simp [F, h2] at h3 h4
      have h01 : x 0 * (x 0 - 1) = 0 := by linear_combination h4
      have h1 : x 1 = 1 - x 0 := by linear_combination h3
      have rest (i : Fin 9) (ha : i ≠ 0) (hb : i ≠ 1) : x i = 0 := by
        have hi : j ⟨i.val - 2, by omega⟩ = i := by ext; simp [j]; omega
        exact hi ▸ hj ⟨i.val - 2, by omega⟩
      rcases mul_eq_zero.mp h01 with h | h
      · right
        funext i
        by_cases ha : i = 0
        · simp [ha, p, h]
        by_cases hb : i = 1
        · simp [hb, p, h1, h]
        simp [p, Equiv.swap_apply_of_ne_of_ne ha hb, rest i ha hb, ha]
      · left
        have h0 := sub_eq_zero.mp h
        funext i
        by_cases ha : i = 0
        · simp [ha, p, h0]
        by_cases hb : i = 1
        · simp [hb, p, h1, h0]
        simp [p, ha, rest i ha hb]
    · have ja (i : Fin 7) : j i ≠ 0 := by unfold j; fin_cases i <;> decide
      have jb (i : Fin 7) : j i ≠ 1 := by unfold j; fin_cases i <;> decide
      have jq (i : Fin 7) : q (j i) = 0 := by
        simp [q, p, Equiv.swap_apply_of_ne_of_ne (ja i) (jb i), ja]
      have hq : q 2 = 0 := jq 0
      change x = p ∨ x = q → _
      rintro (rfl | rfl) e
      · cases e <;> simp [F, p, ja, show (2 : Fin 9) ≠ 0 by decide]
      · have q0 : q 0 = 0 := by simp [q, p]
        have q1 : q 1 = 1 := by simp [q, p]
        cases e <;> simp [F, jq, hq, q0, q1]
  · intro a
    refine ⟨fun e => by simp, ?_⟩
    intro ha t ht ht'
    apply Set.eq_empty_of_forall_notMem
    intro x hx
    have hl := hx .linear
    have hs := hx (.quadratic 0)
    simp [F] at hl hs
    change x 2 ^ 2 = (1 - t) * a 2 ^ 2 at hs
    rw [hl] at hs
    have he : t * (t - 1) * a 2 ^ 2 = 0 := by linear_combination hs
    exact mul_ne_zero (mul_ne_zero ht (sub_ne_zero.mpr ht')) (pow_ne_zero 2 ha) he
