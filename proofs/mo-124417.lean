import OMAStatements.S_mo_124417
import Mathlib

/-!
Take the integer multiples of 1: it contains 1, and 1/2 = n would give 2n = 1 in the integers.
-/

theorem OMA.solution : type_of% @OMA.S_mo_124417.main := by
  refine ⟨AddSubgroup.zmultiples 1, AddSubgroup.mem_zmultiples 1, ?_⟩
  rintro ⟨n, hn⟩
  have hn' : (n : ℚ) = 1 / 2 := by simpa using hn
  have h2 : ((2 * n : ℤ) : ℚ) = ((1 : ℤ) : ℚ) := by
    push_cast
    rw [hn']
    norm_num
  have h3 : 2 * n = 1 := Int.cast_injective h2
  omega
