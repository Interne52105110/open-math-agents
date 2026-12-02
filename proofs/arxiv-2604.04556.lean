import OMAStatements.S_arxiv_2604_04556
import Mathlib

/-!
Entry (a, c) of S * star S is (1/k) * sum over b of psi (b * (a - c)), using conj (psi x) = psi (-x)
and sqrt k * sqrt k = k. Since the standard character is primitive, the sum is k when a = c and
0 otherwise, so S * star S = 1.
-/

theorem OMA.solution : type_of% @OMA.S_arxiv_2604_04556.main := by
  intro k _
  rw [Matrix.mem_unitaryGroup_iff]
  have hk : (k : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne k)
  have hs : (Real.sqrt k : ℂ) * (Real.sqrt k : ℂ) = k := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (Nat.cast_nonneg _), Complex.ofReal_natCast]
  ext a c
  rw [Matrix.mul_apply, Matrix.one_apply]
  have hterm : ∀ b, OMA.S_arxiv_2604_04556.modularS k a b *
      star (OMA.S_arxiv_2604_04556.modularS k c b) = ZMod.stdAddChar (b * (a - c)) / k := by
    intro b
    rw [OMA.S_arxiv_2604_04556.modularS, OMA.S_arxiv_2604_04556.modularS, star_div₀,
      Complex.star_def, Complex.conj_ofReal, ← AddChar.map_neg_eq_conj, div_mul_div_comm, hs,
      ← AddChar.map_add_eq_mul, show a * b + -(c * b) = b * (a - c) by ring]
  refine (Finset.sum_congr rfl fun b _ => hterm b).trans ?_
  rw [← Finset.sum_div,
    AddChar.sum_mulShift _ (ZMod.isPrimitive_stdAddChar k), ZMod.card]
  by_cases h : a = c
  · rw [if_pos (sub_eq_zero.mpr h), if_pos h, div_self hk]
  · rw [if_neg (sub_ne_zero.mpr h), if_neg h, Nat.cast_zero, zero_div]
