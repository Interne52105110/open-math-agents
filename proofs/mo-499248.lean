import OMAStatements.S_mo_499248
import Mathlib

/-!
The two coefficient ranges are disjoint. Testing each range separately
forces both polynomials to vanish, even over the rationals.
-/

open OMA.S_mo_499248 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_499248.main) := by
  intro h
  obtain ⟨a, b, hab⟩ := (h ℚ inferInstance).exists_pair_ne
  have hz (p : GlobalSectionsO_neg1 ℚ) : p.val = (0, 0) := by
    apply Prod.ext
    · apply Polynomial.ext
      intro i
      simpa [show ¬ (i : ℤ) ≤ -1 by omega] using p.property (i : ℤ)
    · apply Polynomial.ext
      intro i
      have hi := p.property (-1 - (i : ℤ))
      rw [if_neg (by omega), if_pos (by omega),
        show (-1 - (-1 - (i : ℤ))).toNat = i by omega] at hi
      exact hi.symm.trans (Polynomial.coeff_zero _).symm
  exact hab (Subtype.ext ((hz a).trans (hz b).symm))
