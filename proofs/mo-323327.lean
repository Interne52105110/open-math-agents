import OMAStatements.S_mo_323327
import Mathlib

/-!
Evaluate module maps at one and test supercentrality on a coordinate idempotent.
The centralizer condition puts the proposed involution in the commutative image.
-/

open OMA.S_mo_323327 in
theorem OMA.solution : type_of% @OMA.S_mo_323327.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro T
    unfold act
    constructor
    · intro h
      exact ⟨T 1, fun v => by rw [mul_comm (T 1)]; simpa only [mul_one] using h v 1⟩
    · rintro ⟨b, hb⟩ a v
      rw [hb, hb, mul_left_comm]
  · intro z
    constructor
    · exact fun _ => ⟨z, rfl⟩
    · intro _ a
      simp [mul_comm]
  · rintro ⟨x, y⟩
    constructor
    · intro h
      have e := congrArg Prod.fst (h (1, 0)).2
      change (x - y) * 1 = 0 * (x - y) at e
      rw [mul_one, zero_mul, sub_eq_zero] at e
      subst y
      exact ⟨x, rfl⟩
    · rintro ⟨c, hc⟩
      change (x, y) = (c, c) at hc
      cases hc
      intro a
      simp [mul_comm]
  · intro D _ _ L R hinj hcentral
    rintro ⟨P, hp, h⟩
    obtain ⟨b, rfl⟩ := hcentral P (fun c => by
      have hr : R c = algebraMap ℂ D c := R.commutes c
      rw [hr, Algebra.commutes])
    have e := congrArg (fun t => t * L b) (h (1, 0))
    change L b * L (1, 0) * L b = L (0, 1) * L b * L b at e
    rw [← map_mul, mul_comm b, map_mul, mul_assoc, hp, mul_one, mul_assoc, hp, mul_one] at e
    have bad : ((1, 0) : Diag) = (0, 1) := hinj e
    exact one_ne_zero (congrArg Prod.fst bad)
