import OMAStatements.S_mo_202163
import Mathlib

/-!
Left and right multiplication by `q` commute, and `Module.End k A` has characteristic `p`, so by
Frobenius `(L - R) ^ (p ^ j) = mulLeft (q ^ p ^ j) - mulRight (q ^ p ^ j)`. This vanishes exactly
when `q ^ p ^ j` is central; a nilpotency exponent `N` is bounded by `p ^ N`.
-/

theorem OMA.solution : type_of% @OMA.S_mo_202163.main := by
  intro p hp k A _ _ _ _ _ q
  have : CharP (Module.End k A) p :=
    charP_of_injective_algebraMap (algebraMap k (Module.End k A)).injective p
  have key : ∀ j : ℕ, (LinearMap.mulLeft k q - LinearMap.mulRight k q : Module.End k A) ^ (p ^ j)
      = LinearMap.mulLeft k (q ^ (p ^ j)) - LinearMap.mulRight k (q ^ (p ^ j)) := by
    intro j
    rw [sub_pow_expChar_pow_of_commute p j (LinearMap.commute_mulLeft_right q q),
      LinearMap.pow_mulLeft, LinearMap.pow_mulRight]
  constructor
  · rintro ⟨N, hN⟩
    refine ⟨N, fun h => ?_⟩
    have h0 : (LinearMap.mulLeft k q - LinearMap.mulRight k q : Module.End k A) ^ (p ^ N) = 0 :=
      pow_eq_zero_of_le (Nat.lt_pow_self hp.out.one_lt).le hN
    rw [key] at h0
    have h1 := LinearMap.congr_fun h0 h
    simp only [LinearMap.sub_apply, LinearMap.mulLeft_apply, LinearMap.mulRight_apply,
      LinearMap.zero_apply] at h1
    exact sub_eq_zero.mp h1
  · rintro ⟨j, hj⟩
    refine ⟨p ^ j, ?_⟩
    rw [key]
    refine LinearMap.ext fun h => ?_
    simp only [LinearMap.sub_apply, LinearMap.mulLeft_apply, LinearMap.mulRight_apply,
      LinearMap.zero_apply, hj h, sub_self]
