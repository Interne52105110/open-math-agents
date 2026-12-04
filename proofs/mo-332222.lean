import OMAStatements.S_mo_332222
import Mathlib

/-! If the characteristic `p` of `K` were positive, then `cl p = p • cl 1 = (p : K) • cl 1 = 0`, so
the map `a ↦ a • cl p` would be zero, hence not injective on the field `K`. -/

theorem OMA.solution : type_of% @OMA.S_mo_332222.main := by
  intro K _ H2 _ _ cl h
  by_contra hp
  have hpos : 0 < ringChar K := Nat.pos_of_ne_zero hp
  have hcast : ((ringChar K : ℕ) : K) = 0 := CharP.cast_eq_zero K (ringChar K)
  have h1 : ((ringChar K : ℕ) : ℤ) = ringChar K • (1 : ℤ) := by
    rw [nsmul_eq_mul, mul_one]
  have hcl : cl ((ringChar K : ℕ) : ℤ) = 0 := by
    rw [h1, map_nsmul, ← Nat.cast_smul_eq_nsmul K, hcast, zero_smul]
  have hinj := (h (ringChar K) hpos).1
  have h01 : (0 : K) = 1 := hinj (by simp only [hcl, smul_zero])
  exact zero_ne_one h01
