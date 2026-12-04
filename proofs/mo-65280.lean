import OMAStatements.S_mo_65280
import Mathlib

/-!
A section s of π would be injective, so it would send a 3-cycle c of S₃ to an element g ≠ 1 of the
infinite dihedral group with g ^ 3 = 1. But (r i) ^ 3 = r (3 i) is 1 only for i = 0, and
(sr i) ^ 3 = sr i is never 1, so no such element exists.
-/

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_65280.main) := by
  rintro ⟨π, -, -, s, hs⟩
  let c : Equiv.Perm (Fin 3) := Equiv.swap 0 1 * Equiv.swap 0 2
  have hc3 : c ^ 3 = 1 := by decide
  have hc1 : c ≠ 1 := by decide
  have hπ : π (s c) = c := DFunLike.congr_fun hs c
  have h3 : (s c) ^ 3 = 1 := by rw [← map_pow, hc3, map_one]
  have hne : s c ≠ 1 := by
    intro h
    apply hc1
    rw [← hπ, h, map_one]
  generalize s c = g at h3 hne
  cases g with
  | r i =>
    rw [pow_three, DihedralGroup.r_mul_r, DihedralGroup.r_mul_r, DihedralGroup.one_def] at h3
    have h : i + (i + i) = 0 := DihedralGroup.r.inj h3
    have key : ∀ j : ℤ, j + (j + j) = 0 → j = 0 := by omega
    exact hne (congrArg DihedralGroup.r (key i h))
  | sr i =>
    rw [pow_three, DihedralGroup.sr_mul_sr, DihedralGroup.sr_mul_r, DihedralGroup.one_def] at h3
    cases h3
