import OMAStatements.S_mo_247982
import Mathlib

/-!
For `p = 2` the numbers `2 + 1 = 3` and `4 + 1 = 5` have no proper divisor, while `8 + 1 = 9` is
divisible by `3`; so the least exponent is `3`, with divisor `3`. For an odd prime `p` the number
`p + 1` is even and larger than `2`, so the exponent `1` already works, with divisor `2`.
-/

theorem OMA.solution : type_of% @OMA.S_mo_247982.main := by
  intro p hp k₀
  by_cases h2 : p = 2
  · have hk : k₀ = 3 := if_pos h2
    rw [hk, h2]
    refine ⟨⟨⟨by norm_num, 3, by norm_num, by norm_num, by norm_num⟩, ?_⟩,
      3, by norm_num, le_refl 3, by norm_num, by norm_num⟩
    rintro k ⟨hk0, d, hd1, hd2, hd3⟩
    by_contra hlt
    rw [not_le] at hlt
    interval_cases k
    · have hd2' : d < 3 := hd2
      have hd3' : d ∣ 3 := hd3
      interval_cases d
      omega
    · have hd2' : d < 5 := hd2
      have hd3' : d ∣ 5 := hd3
      interval_cases d <;> omega
  · have hk : k₀ = 1 := if_neg h2
    rw [hk]
    obtain ⟨m, hm⟩ := hp.eq_two_or_odd'.resolve_left h2
    have hp2 := hp.two_le
    have hmem : 1 < 2 ∧ 2 < p ^ 1 + 1 ∧ 2 ∣ p ^ 1 + 1 := by
      rw [pow_one]
      exact ⟨by norm_num, by omega, ⟨m + 1, by omega⟩⟩
    refine ⟨⟨⟨Nat.one_pos, 2, hmem⟩, ?_⟩, 2, hmem.1, by norm_num, hmem.2.1, hmem.2.2⟩
    rintro k ⟨hk0, -⟩
    exact hk0
