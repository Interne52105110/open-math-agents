import OMAStatements.S_mo_234939
import Mathlib

/-!
Take `m = N!`. If `H` has finite index `k ≤ N`, then `k • 1 ∈ H` and `k ∣ N!`, so `N! ∈ H`,
a contradiction. Hence the index exceeds `N`.
-/

theorem OMA.solution : type_of% @OMA.S_mo_234939.main := by
  intro N
  refine ⟨(Nat.factorial N : ℤ), Nat.cast_ne_zero.2 (Nat.factorial_ne_zero N), ?_⟩
  intro H hH hm
  by_contra hle
  rw [not_lt] at hle
  have hk : H.index ≠ 0 := AddSubgroup.finiteIndex_iff.1 hH
  have h1 : H.index • (1 : ℤ) ∈ H := AddSubgroup.nsmul_index_mem H 1
  obtain ⟨c, hc⟩ := Nat.dvd_factorial (Nat.pos_of_ne_zero hk) hle
  apply hm
  have h2 := AddSubgroup.zsmul_mem H h1 (c : ℤ)
  convert h2 using 1
  rw [hc, zsmul_eq_mul, nsmul_eq_mul, mul_one]
  push_cast
  ring
