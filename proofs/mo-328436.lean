import OMAStatements.S_mo_328436
import Mathlib

/-!
All identities follow by expanding the bilinear pairing and using its symmetry. For the Hodge
index step, if `B.D = 0` then `x = (D.D) B - (B.B) D` is orthogonal to `H = B + D` and has
`x.x = (B.B)(D.D)(B.B + D.D) > 0`, contradicting negative semidefiniteness. The concrete
lattice facts are decided by computation, with `H_S = 3l - E_1 - ... - E_6`, `C = E_1 + E_2`.
-/

theorem OMA.solution : type_of% @OMA.S_mo_328436.main := by
  refine ⟨?_, ⟨?_, ?_, ⟨⟨?_, ?_⟩, ?_, ?_, ?_, ?_⟩⟩, ⟨?_, ?_⟩⟩
  · intro M _ I K_X L_S H A B D
    dsimp only
    refine ⟨?_, ?_, ?_, ?_⟩
    · simp only [OMA.S_mo_328436.twoPaMinusTwo, map_add]
      ring
    · intro h1
      rw [h1]
      simp only [OMA.S_mo_328436.twoPaMinusTwo, map_add, map_smul, LinearMap.smul_apply,
        smul_eq_mul]
      ring
    · intro h1 h2
      rw [h1] at h2
      have hA : A = (2 : ℤ) • H - (2 : ℤ) • B := eq_sub_of_add_eq h2.symm
      rw [hA, h1]
      simp only [OMA.S_mo_328436.twoPaMinusTwo, map_add, map_sub, map_smul,
        LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul]
      linear_combination (-4) * I.symm H B
    · intro h1
      rw [h1]
      simp only [OMA.S_mo_328436.twoPaMinusTwo, map_add, LinearMap.add_apply]
      linear_combination I.symm D B
  · intro M _ I K_S H B D hH hHBD hB hD hBD
    subst hHBD
    have hs := I.symm D B
    have hB' : I.dot (B + D) B = I.dot B B + I.dot D B := by
      rw [map_add, LinearMap.add_apply]
    have hD' : I.dot (B + D) D = I.dot B D + I.dot D D := by
      rw [map_add, LinearMap.add_apply]
    have he1 : 1 ≤ I.dot B D := by
      by_contra hlt
      have he : I.dot B D = 0 := by omega
      have hp : 0 < I.dot B B := by
        have h := hB
        rw [hB', hs, he, add_zero] at h
        exact h
      have hq : 0 < I.dot D D := by
        have h := hD
        rw [hD', he, zero_add] at h
        exact h
      have hx0 : I.dot (B + D) (I.dot D D • B - I.dot B B • D) = 0 := by
        rw [map_sub, map_smul, map_smul, smul_eq_mul, smul_eq_mul, hB', hD', hs, he]
        ring
      have hxx : I.dot (I.dot D D • B - I.dot B B • D) (I.dot D D • B - I.dot B B • D) =
          I.dot B B * I.dot D D * (I.dot B B + I.dot D D) := by
        simp only [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul,
          hs, he]
        ring
      have hle := hH.2 _ hx0
      rw [hxx] at hle
      exact absurd hle (not_le.mpr (mul_pos (mul_pos hp hq) (add_pos hp hq)))
    have key : OMA.S_mo_328436.twoPaMinusTwo I K_S (B + D) -
        OMA.S_mo_328436.twoPaMinusTwo I K_S B =
        OMA.S_mo_328436.twoPaMinusTwo I K_S D + 2 * I.dot B D := by
      simp only [OMA.S_mo_328436.twoPaMinusTwo, map_add, LinearMap.add_apply]
      linear_combination I.symm D B
    refine ⟨he1, ?_, ?_⟩
    · intro h
      linarith
    · intro h1 h2
      rcases h1 with h1 | h1 <;> linarith
  · intro M _ I K_S L_S H A B h1 h2 hAL hAB hAK
    have h2' := h2
    rw [h1] at h2'
    have hA : A = (2 : ℤ) • H - (2 : ℤ) • B := eq_sub_of_add_eq h2'.symm
    have key : 4 * (OMA.S_mo_328436.twoPaMinusTwo I K_S H -
        OMA.S_mo_328436.twoPaMinusTwo I K_S B) =
        I.dot A L_S + 2 * I.dot A B + 2 * I.dot A K_S := by
      rw [hA, h1]
      simp only [OMA.S_mo_328436.twoPaMinusTwo, map_add, map_sub, map_smul,
        LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul]
      linear_combination (-4) * I.symm H B
    linarith
  · show (0 : ℤ) < 2 * 2
    norm_num
  · intro x hx
    change (2 : ℤ) * x = 0 at hx
    show x * x ≤ 0
    have hx0 : x = 0 := by omega
    rw [hx0]
    norm_num
  · norm_num
  · show (0 : ℤ) < 2 * 1
    norm_num
  · show (1 : ℤ) * (1 + -3) = 2 * (2 + -3)
    norm_num
  · show (1 : ℤ) * (1 + -3) = -2
    norm_num
  · intro M _ I H_S C C' d e hd hC
    dsimp only
    have h1 : I.dot (C + C') H_S = I.dot (e • H_S) H_S := by rw [hC]
    rw [map_add, LinearMap.add_apply, map_smul, LinearMap.smul_apply, smul_eq_mul, hd] at h1
    have h2 : I.dot C (C + C') = I.dot C (e • H_S) := by rw [hC]
    rw [map_add, map_smul, smul_eq_mul] at h2
    have h3 : I.dot C' (C + C') = I.dot C' (e • H_S) := by rw [hC]
    rw [map_add, map_smul, smul_eq_mul] at h3
    refine ⟨?_, ?_⟩
    · linear_combination h1
    · simp only [OMA.S_mo_328436.twoPaMinusTwo, map_add, map_smul, smul_eq_mul]
      linear_combination h2 - h3 - I.symm C C'
  · refine ⟨![3, -1, -1, -1, -1, -1, -1], ![0, 1, 1, 0, 0, 0, 0],
      ![6, -3, -3, -2, -2, -2, -2], ?_⟩
    decide +kernel
