import OMAStatements.S_mo_361251
import Mathlib

/-!
Use the quadratic discriminant formula. Both linear coefficients are
odd, so their squares are one modulo eight. The constant coefficients
agree modulo two and enter the formula with a factor of four.
-/

open Polynomial in
theorem OMA.solution : type_of% @OMA.S_mo_361251.main := by
  intro f g hf hg df dg he ho
  have formula (p : ℤ[X]) (hp : p.Monic) (hd : p.natDegree = 2) :
      p.discr = p.coeff 1 ^ 2 - 4 * p.coeff 0 := by
    have hd' : p.degree = 2 := by
      rw [degree_eq_natDegree hp.ne_zero, hd, Nat.cast_two]
    have hc : p.coeff 2 = 1 := by
      rw [← hd, coeff_natDegree]
      exact hp
    rw [discr_of_degree_eq_two hd', hc, mul_one]
  have same (i : ℕ) : f.coeff i % 2 = g.coeff i % 2 := by
    have e : (f.map (Int.castRingHom (ZMod 2))).coeff i =
        (g.map (Int.castRingHom (ZMod 2))).coeff i :=
      congrArg (fun p : (ZMod 2)[X] => p.coeff i) he
    rw [coeff_map, coeff_map] at e
    exact (ZMod.intCast_eq_intCast_iff' _ _ 2).mp e
  rw [formula f hf df, Int.odd_iff] at ho
  rw [formula f hf df, formula g hg dg, Int.ModEq]
  have oddLinear : f.coeff 1 % 2 = 1 := by
    have h : f.coeff 1 ^ 2 % 2 = 1 := by omega
    rw [sq, Int.mul_emod] at h
    by_contra hn
    rw [show f.coeff 1 % 2 = 0 by omega] at h
    norm_num at h
  have oddSquare (z : ℤ) (hz : z % 2 = 1) : z ^ 2 % 8 = 1 := by
    rw [sq, Int.mul_emod]
    have hr : z % 8 = 1 ∨ z % 8 = 3 ∨ z % 8 = 5 ∨ z % 8 = 7 := by omega
    rcases hr with h | h | h | h <;> rw [h] <;> decide
  have h₀ := same 0
  have h₁ := oddSquare _ oddLinear
  have h₂ := oddSquare (g.coeff 1) ((same 1).symm.trans oddLinear)
  omega
