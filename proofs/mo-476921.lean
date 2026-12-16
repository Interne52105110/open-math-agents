import OMAStatements.S_mo_476921
import Mathlib

/-!
Distinct exponents force a ratio larger than every natural number.
A rational ratio has a natural upper bound, so fixed points have equal exponents.
Transport the equation through ring equivalences and rescale the parameter.
-/

open OMA.S_mo_476921 in
theorem OMA.solution : type_of% @OMA.S_mo_476921.main := by
  have basic (F : Type) [Field F] [LinearOrder F] [IsStrictOrderedRing F]
      (S : SurrealLikeField F) : S.omega 0 = 1 ∧ (∀ x, S.omega (-x) = (S.omega x)⁻¹) ∧
      StrictMono S.omega ∧ Function.Injective S.omega := by
    have z : S.omega 0 = 1 := by
      apply mul_left_cancel₀ (S.omega_pos 0).ne'
      rw [← S.omega_add, zero_add, mul_one]
    have m : StrictMono S.omega := fun x y h => by simpa using S.omega_dom x y h 1
    refine ⟨z, ?_, m, m.injective⟩
    intro x
    apply eq_inv_of_mul_eq_one_left
    rw [← S.omega_add, neg_add_cancel, z]
  have uniq (F : Type) [Field F] [LinearOrder F] [IsStrictOrderedRing F]
      (S : SurrealLikeField F) (c : F) (hc : 0 < c) :
      (∀ x y, x = S.omega (-c * x) → y = S.omega (-c * y) → x = y) ∧
      (∀ x, x = S.omega (-c * x) → 0 < x ∧ ∀ n : ℕ, (n : F) * x < 1) := by
    constructor
    · intro x y hx hy
      have anti : StrictAnti (fun t => S.omega (-c * t)) :=
        fun _ _ h => (basic F S).2.2.1 (mul_lt_mul_of_neg_left h (neg_neg_of_pos hc))
      rcases lt_trichotomy x y with h | h | h
      · exact False.elim (h.asymm (hy.trans_lt ((anti h).trans_eq hx.symm)))
      · exact h
      · exact False.elim (h.asymm (hx.trans_lt ((anti h).trans_eq hy.symm)))
    · intro x hx
      have xp := (S.omega_pos _).trans_eq hx.symm
      refine ⟨xp, fun n => ?_⟩
      have t := S.omega_dom _ 0 (mul_neg_of_neg_of_pos (neg_neg_of_pos hc) xp) n
      rwa [← hx, (basic F S).1] at t
  have spec (F : Type) [Field F] [LinearOrder F] [IsStrictOrderedRing F]
      (S : SurrealLikeField F) (q r : ℚ) (hq : InFixedPointSpec S q)
      (hr : InFixedPointSpec S r) : q = r := by
    obtain ⟨qp, x, hx⟩ := hq
    obtain ⟨rp, y, hy⟩ := hr
    have bound (a b : ℚ) (u v : F) (pa : 0 < a) (pb : 0 < b)
        (hu : u = S.omega (-(a : F) * u)) (hv : v = S.omega (-(b : F) * v)) :
        -(b : F) * v ≤ -(a : F) * u := by
      by_contra! h
      obtain ⟨n, hn⟩ := exists_nat_gt (a / b)
      have t : (a : F) < (n : F) * b := by exact_mod_cast (div_lt_iff₀ pb).mp hn
      have d := S.omega_dom _ _ h n
      rw [← hu, ← hv] at d
      have up := (S.omega_pos _).trans_eq hu.symm
      have bp : (0 : F) < b := Rat.cast_pos.mpr pb
      have e := (mul_lt_mul_of_pos_right t up).trans_eq (show (n : F) * b * u =
        (b : F) * (n * u) by ring)
      rw [neg_mul, neg_mul, neg_lt_neg_iff] at h
      exact h.asymm (e.trans (mul_lt_mul_of_pos_left d bp))
    have e := le_antisymm (bound q r x y qp rp hx hy) (bound r q y x rp qp hy hx)
    have xy := hx.trans ((congrArg S.omega e.symm).trans hy.symm)
    subst y
    have h := mul_right_cancel₀ ((S.omega_pos _).trans_eq hx.symm).ne' e
    have t : (q : F) = r := neg_injective h.symm
    exact_mod_cast t
  have transport {F K : Type} [Field F] [LinearOrder F] [IsStrictOrderedRing F]
      [Field K] [LinearOrder K] [IsStrictOrderedRing K] {S : SurrealLikeField F}
      {T : SurrealLikeField K} (e : SurrealLikeIso S T) (q : ℚ) (x : F) :
      x = S.omega (-(q : F) * x) ↔ e.toEquiv x = T.omega (-(q : K) * e.toEquiv x) := by
    let f : F ≃+* K := { e.toEquiv with map_add' := e.map_add, map_mul' := e.map_mul }
    have m : e.toEquiv (-(q : F) * x) = -(q : K) * e.toEquiv x := by
      change f (-(q : F) * x) = -(q : K) * f x
      rw [map_mul, map_neg, map_ratCast]
    have h : e.toEquiv x = e.toEquiv (S.omega (-(q : F) * x)) ↔ x = S.omega (-(q : F) * x) := e.toEquiv.injective.eq_iff
    rw [e.map_omega, m] at h
    exact h.symm
  have iso (F K : Type) [Field F] [LinearOrder F] [IsStrictOrderedRing F]
      [Field K] [LinearOrder K] [IsStrictOrderedRing K] (S : SurrealLikeField F)
      (T : SurrealLikeField K) (e : SurrealLikeIso S T) (q : ℚ) :
      InFixedPointSpec S q ↔ InFixedPointSpec T q := by
    constructor
    · rintro ⟨p,x,h⟩
      exact ⟨p, _, (transport e q x).mp h⟩
    · rintro ⟨p,y,h⟩
      obtain ⟨x,rfl⟩ := e.toEquiv.surjective y
      exact ⟨p, x, (transport e q x).mpr h⟩
  refine ⟨basic, uniq, spec, iso, ?_, ?_⟩
  · intro F _ _ _ S e
    constructor
    · intro q x p h
      exact (uniq F S _ (Rat.cast_pos.mpr p)).1 _ _ ((transport e q x).mp h) h
    · intro n
      induction n with
      | zero =>
        change e.toEquiv 0 = 0
        have h := e.map_add 0 0
        rw [zero_add] at h
        exact (add_left_cancel (h.symm.trans (add_zero _).symm))
      | succ n ih => rw [iterOmega, e.map_omega, ih]
  · intro F _ _ _ S hs
    have res (r : ℚ) (p : 0 < r) (q : ℚ) : InFixedPointSpec (S.rescale r p) q ↔ q = r⁻¹ := by
      have h : InFixedPointSpec (S.rescale r p) r⁻¹ := by
        obtain ⟨_,x,hx⟩ := hs
        refine ⟨inv_pos.mpr p,x,?_⟩
        change x = S.omega ((r : F) * (-((r⁻¹ : ℚ) : F) * x))
        rw [Rat.cast_inv, ← mul_assoc, mul_neg, mul_inv_cancel₀ (show (0 : F) < r from Rat.cast_pos.mpr p).ne']
        rwa [Rat.cast_one] at hx
      exact ⟨fun t => spec F _ _ _ t h, fun t => t.symm ▸ h⟩
    refine ⟨res, fun a b pa pb ne => ⟨fun e => ?_⟩⟩
    exact ne (inv_injective ((res b pb a⁻¹).mp
      ((iso F F _ _ e _).mp ((res a pa _).mpr rfl))))
