import OMAStatements.S_mo_444089
import Mathlib

/-!
The statement is false. Take a prime p > C with p = 1 mod 4 and K = ZMod p, so -1 is a square.
Let `a` enumerate all of K. Then every element t of K satisfies t + y₀ ^ 2 = y i ^ 2 for some i,
so every element of K is a square, contradicting the existence of a nonsquare in odd characteristic.
-/

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_444089.main) := by
  rintro ⟨C, h⟩
  obtain ⟨p, hp, hCp, hmod⟩ := Nat.exists_prime_gt_modEq_one (k := 4) C (by norm_num)
  have hpf : Fact p.Prime := ⟨hp⟩
  have h4 : p % 4 = 1 := hmod
  have hC : C < ringChar (ZMod p) := by rw [ZMod.ringChar_zmod_n]; exact hCp
  have hj : ∃ j : ZMod p, j ^ 2 = -1 := by
    obtain ⟨r, hr⟩ := (ZMod.exists_sq_eq_neg_one_iff (p := p)).mpr (by omega)
    exact ⟨r, by rw [sq]; exact hr.symm⟩
  have h2 : ringChar (ZMod p) ≠ 2 := by rw [ZMod.ringChar_zmod_n]; omega
  obtain ⟨b, hb⟩ := FiniteField.exists_nonsquare h2
  obtain ⟨y₀, y, hy⟩ := h (ZMod p) hC hj _ (Fintype.equivFin (ZMod p)).symm
    (Equiv.injective _)
  have hi := hy (Fintype.equivFin (ZMod p) (b - y₀ ^ 2))
  rw [Equiv.symm_apply_apply] at hi
  exact hb ⟨y (Fintype.equivFin (ZMod p) (b - y₀ ^ 2)), by linear_combination -hi⟩
