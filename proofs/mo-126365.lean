import OMAStatements.S_mo_126365
import Mathlib

/-!
Clear the denominator using divisibility. Associativity cancels the last
remainders in the carry identity. Four values of a proposed integral
coboundary would give an odd number equal to twice an integer.
-/

open OMA.S_mo_126365 in
theorem OMA.solution : type_of% @OMA.S_mo_126365.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro G f m ha hm
    have nz : m ≠ 0 := by omega
    constructor
    · intro c hc x y z t
      apply mul_left_cancel₀ nz
      simp only [cobound3, bockstein, mul_add, mul_sub, Int.mul_ediv_cancel' (hc _ _ _),
        mul_zero]
      simp only [cobound2, ha]
      omega
    · intro c d η hc hd
      choose a h using hd
      refine ⟨a, fun x y z => ?_⟩
      have e : cobound2 f d x y z =
          cobound2 f c x y z + m * cobound2 f a x y z := by
        have h1 := h y z
        have h2 := h (f x y) z
        have h3 := h x (f y z)
        have h4 := h x y
        simp only [cobound1, ha] at h1 h2 h3 h4
        unfold cobound2
        linear_combination h1 - h2 + h3 - h4
      have hd' : m ∣ cobound2 f d x y z := e.symm ▸
        dvd_add (hc x y z) (dvd_mul_right m (cobound2 f a x y z))
      apply mul_left_cancel₀ nz
      rw [mul_sub, bockstein, bockstein, Int.mul_ediv_cancel' hd',
        Int.mul_ediv_cancel' (hc x y z), e, add_sub_cancel_left]
  · intro G f o m c ha ho hm hn hc
    have assoc (x y z : G × ℤ) :
        extMul f m c (extMul f m c x y) z = extMul f m c x (extMul f m c y z) := by
      refine Prod.ext (ha x.1 y.1 z.1) ?_
      simp only [extMul]
      apply Int.modEq_iff_dvd.mpr
      obtain ⟨k,hk⟩ := hc x.1 y.1 z.1
      unfold cobound2 at hk
      let a := x.2 + y.2 + c x.1 y.1
      let b := y.2 + z.2 + c y.1 z.1
      refine ⟨k + a / m - b / m, ?_⟩
      change x.2 + b % m + c x.1 (f y.1 z.1) -
        (a % m + z.2 + c (f x.1 y.1) z.1) = _
      rw [show a % m = a - m * (a / m) by have := Int.emod_add_mul_ediv a m; omega,
        show b % m = b - m * (b / m) by have := Int.emod_add_mul_ediv b m; omega]
      unfold a b
      linear_combination hk
    refine ⟨fun _ _ _ _ _ _ => assoc _ _ _, ?_, ?_, ?_⟩
    · intro g z hz hz'
      simp [extMul, (ho g).1, (ho g).2, (hn g).1, (hn g).2, Int.emod_eq_of_lt hz hz']
    · intro a b
      simp [transgrCochain, fiberFundCocycle, (hn o).1]
    · intro x y z a b d _ _ _ _ _ _
      have carry (u v : G × ℤ) :
          m * transgrCochain m c u v =
            u.2 + v.2 + c u.1 v.1 - (extMul f m c u v).2 := by
        apply Int.mul_ediv_cancel'
        exact ⟨(u.2 + v.2 + c u.1 v.1) / m, sub_eq_iff_eq_add'.mpr
          (Int.emod_add_mul_ediv _ _).symm⟩
      apply mul_left_cancel₀ (show m ≠ 0 by omega)
      rw [bockstein, Int.mul_ediv_cancel' (hc x y z)]
      simp only [cobound2, mul_sub, mul_add, carry, assoc]
      simp only [extMul]
      ring
  · decide
  · decide
  · intro η h
    have a := h (true,false) (true,false) (false,true)
    have b := h (true,false) (false,true) (true,false)
    have c := h (false,true) (true,false) (true,false)
    have d := h (false,true) (false,false) (false,true)
    norm_num [bockstein, cobound2, v4Mul, d8Cocycle] at a b c d
    omega
