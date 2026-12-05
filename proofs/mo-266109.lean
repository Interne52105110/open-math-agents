import OMAStatements.S_mo_266109
import Mathlib

/-!
Each element of the p-group `P` has order a power of `p`, so its image in `G` has order dividing
both a power of `p` and `|G|`, which are coprime: the image is trivial and `P ≤ ker f`. Hence the
corestriction `I →* f.range` factors through `I ⧸ P`, giving a surjection from a cyclic group
onto `f.range`, which is therefore cyclic.
-/

theorem OMA.solution : type_of% @OMA.S_mo_266109.main := by
  intro p _ I G _ _ _ P _ _ hP hquot hcop f
  have hker : P ≤ f.rangeRestrict.ker := by
    intro x hx
    rw [MonoidHom.mem_ker]
    obtain ⟨k, hk⟩ := hP ⟨x, hx⟩
    have hk' : x ^ p ^ k = 1 := congrArg Subtype.val hk
    have h1 : orderOf (f x) = 1 :=
      Nat.eq_one_of_dvd_coprimes (Nat.Coprime.pow_left k hcop)
        (orderOf_dvd_of_pow_eq_one (by rw [← map_pow, hk', map_one])) orderOf_dvd_card
    rw [orderOf_eq_one_iff] at h1
    exact Subtype.ext h1
  have hs : Function.Surjective (QuotientGroup.lift P f.rangeRestrict hker) := by
    intro y
    obtain ⟨x, hx⟩ := f.rangeRestrict_surjective y
    exact ⟨(x : I ⧸ P), hx⟩
  exact isCyclic_of_surjective _ hs
