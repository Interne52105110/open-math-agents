import OMAStatements.S_mo_443018
import Mathlib

/-!
Use the universal property of the generators and the canonical rational cast. Clearing denominators gives the subgroup claim.
-/

theorem OMA.solution : type_of% @OMA.S_mo_443018.main := by
  refine ⟨fun M _ => (multiplesHom M).symm.bijective, ?_, ?_, ?_, ?_⟩
  · intro G _
    constructor
    · intro f g h
      apply AddMonoidHom.ext_int
      simpa using DFunLike.congr_fun h 1
    · intro f
      refine ⟨zmultiplesHom G (f 1), AddMonoidHom.ext_nat ?_⟩
      simp
  · intro K _ f hf
    have : CharZero K := ⟨by
      intro m n h
      apply Int.ofNat_injective
      apply hf
      simpa using h⟩
    exact ⟨Rat.castHom K, Subsingleton.elim _ _, fun _ _ => Subsingleton.elim _ _⟩
  · intro n hn q
    refine ⟨q / n, ?_⟩
    rw [zsmul_eq_mul, mul_div_cancel₀ _ (by exact_mod_cast hn)]
  · rintro H ⟨q, hq, hn⟩
    refine ⟨q.num, Rat.num_ne_zero.mpr hn, ?_⟩
    have h := H.nsmul_mem hq q.den
    rw [(div_eq_iff (by exact_mod_cast q.den_ne_zero : (q.den : ℚ) ≠ 0)).mp q.num_div_den, mul_comm]
    rwa [nsmul_eq_mul] at h
