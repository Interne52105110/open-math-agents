import OMAStatements.S_mo_464562
import Mathlib

/-!
Compare dimensions for the evaluation map. In bidegree (1,0) use the adjugate equations and a perpendicular vector to each row.
-/

open OMA.S_mo_464562 in
theorem OMA.solution : type_of% @OMA.S_mo_464562.main := by
  intro k _ a b E
  let L {m : ℕ} (p : Fin m → (k × k) × (k × k)) :
      (Fin (a+1) × Fin (b+1) → k) →ₗ[k] (Fin m → k) :=
    { toFun := E p
      map_add' := by
        intro x y
        funext i
        simp [E, add_mul, Finset.sum_add_distrib]
      map_smul' := by
        intro c x
        funext i
        simp [E, Finset.mul_sum, mul_assoc] }
  have inj {m : ℕ} (p : Fin m → (k × k) × (k × k)) :
      Function.Injective (L p) ↔ ∀ x, E p x = 0 → x = 0 := by
    constructor
    · intro h x hx
      exact h (hx.trans (map_zero (L p)).symm)
    · intro h x y he
      exact sub_eq_zero.mp (h (x-y) (show L p (x-y) = 0 by rw [map_sub, he, sub_self]))
  refine ⟨?_, ?_, ?_⟩
  · intro p
    rw [← inj]
    exact (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (f := L p) (by simp)).symm
  · intro m hm p
    by_contra! h
    have hh := LinearMap.finrank_le_finrank_of_injective
      ((inj p).mpr fun x hx => by by_contra hn; exact h x hn hx)
    simp at hh
    omega
  · intro ha hb
    subst a b
    intro p
    have ev (x : Fin 2 × Fin 1 → k) (i : Fin 2) :
        E p x i = x (0,0) * (p i).1.1 + x (1,0) * (p i).1.2 := by
      simp [E, Fintype.sum_prod_type, Fin.sum_univ_two]
    constructor
    · intro h hd
      have ha := h (fun j => if j.1 = 0 then (p 0).1.2 else -(p 0).1.1) (by
        funext i
        rw [ev]
        fin_cases i <;> norm_num
        · ring
        · linear_combination -hd)
      have hb := h (fun j => if j.1 = 0 then (p 1).1.2 else -(p 1).1.1) (by
        funext i
        rw [ev]
        fin_cases i <;> norm_num
        · linear_combination hd
        · ring)
      have a0 := congrFun ha (1,0)
      have a1 := congrFun hb (1,0)
      norm_num at a0 a1
      have hc := h (fun j => if j.1 = 0 then 1 else 0) (by
        funext i
        rw [ev]
        fin_cases i <;> norm_num [a0, a1])
      simpa using congrFun hc (0,0)
    · intro hd x hx
      have h0 := congrFun hx 0
      have h1 := congrFun hx 1
      rw [ev, Pi.zero_apply] at h0
      rw [ev, Pi.zero_apply] at h1
      funext ⟨i,j⟩
      fin_cases j
      fin_cases i
      · apply (mul_eq_zero.mp (show _ * x (0,0) = 0 from
          show ((p 0).1.1 * (p 1).1.2 - (p 0).1.2 * (p 1).1.1) * x (0,0) = 0 by
            linear_combination (p 1).1.2 * h0 - (p 0).1.2 * h1)).resolve_left hd
      · exact (mul_eq_zero.mp (show ((p 0).1.1 * (p 1).1.2 - (p 0).1.2 * (p 1).1.1) * x (1,0) = 0 by
          linear_combination (p 0).1.1 * h1 - (p 1).1.1 * h0)).resolve_left hd
