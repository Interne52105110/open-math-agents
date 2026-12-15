import OMAStatements.S_mo_405856
import Mathlib

/-!
Parametrize the excluded cusp by its double root. Orbit-stabilizer gives
both the mass formula and the ordinary count by summing stabilizer orders.
The two coordinate axes contribute the fourth and sixth roots of unity.
-/

open OMA.S_mo_405856 in
theorem OMA.solution : type_of% @OMA.S_mo_405856.main := by
  classical
  have count (F : Type) [Field F] [Fintype F] [Fintype (EllipticModuli F)]
      (h2 : (2 : F) ≠ 0) (h3 : (3 : F) ≠ 0) :
      ellipticModuliCard F = 2 * Fintype.card F - 4 + Nat.gcd 4 (Fintype.card F - 1) +
        Nat.gcd 6 (Fintype.card F - 1) ∧
      ∑ C : EllipticModuli F, (1 : ℚ) / (ellipticClassAutCard F C : ℚ) =
        (Fintype.card F : ℚ) := by
    let q := Fintype.card F
    have hq : 1 < q := Fintype.one_lt_card
    have ho : q % 2 = 1 := by
      apply FiniteField.odd_card_of_char_ne_two
      intro h
      have hh := ringChar.Nat.cast_ringChar (R := F)
      rw [h] at hh
      exact h2 (by simpa using hh)
    let bad := fun p : F × F => 4 * p.1 ^ 3 + 27 * p.2 ^ 2 = 0
    let cusp : F → {p // bad p} := fun t => ⟨(-3*t^2, 2*t^3), by unfold bad; dsimp; ring⟩
    have recover (t : F) : -3 * (cusp t).val.2 / (2 * (cusp t).val.1) = t := by
      by_cases ht : t = 0
      · simp [ht, cusp]
      dsimp [cusp]
      rw [div_eq_iff (mul_ne_zero h2 (mul_ne_zero (neg_ne_zero.mpr h3) (pow_ne_zero _ ht)) : 2 * (-3*t^2) ≠ 0)]
      ring
    have hcusp : Function.Bijective cusp := by
      refine ⟨Function.LeftInverse.injective (g := fun p : {p // bad p} => -3*p.val.2/(2*p.val.1)) recover, ?_⟩
      rintro ⟨⟨a,b⟩, h⟩
      change 4*a^3 + 27*b^2 = 0 at h
      by_cases ha : a = 0
      · subst a
        have h27 : (27 : F) ≠ 0 := by rw [show (27 : F) = 3^3 by ring]; exact pow_ne_zero _ h3
        simp [h27] at h
        exact ⟨0, Subtype.ext (by simp [cusp, h])⟩
      refine ⟨-3*b/(2*a), Subtype.ext (Prod.ext ?_ ?_)⟩
      · change -3*(-3*b/(2*a))^2 = a
        rw [div_pow, ← mul_div_assoc, div_eq_iff (pow_ne_zero _ (mul_ne_zero h2 ha))]
        linear_combination -h
      · change 2*(-3*b/(2*a))^3 = b
        rw [div_pow, ← mul_div_assoc, div_eq_iff (pow_ne_zero _ (mul_ne_zero h2 ha))]
        linear_combination -2*b*h
    let _ : Fintype (ShortWeierstrass F) := by unfold ShortWeierstrass; infer_instance
    have size : Fintype.card (ShortWeierstrass F) = q * (q-1) := by
      have hb : Fintype.card {p // bad p} = q :=
        (Fintype.card_congr (Equiv.ofBijective cusp hcusp)).symm
      change Fintype.card {p // ¬ bad p} = _
      rw [Fintype.card_subtype_compl, hb, Fintype.card_prod, Nat.mul_sub, Nat.mul_one]
    clear recover hcusp cusp bad
    let act : Fˣ → ShortWeierstrass F → ShortWeierstrass F := fun u E =>
      ⟨(u.val^4 * E.val.1, u.val^6 * E.val.2), by
        dsimp
        rw [show 4*(u.val^4 * E.val.1)^3 + 27*(u.val^6 * E.val.2)^2 =
          u.val^12 * (4*E.val.1^3 + 27*E.val.2^2) by ring]
        exact mul_ne_zero (pow_ne_zero 12 u.ne_zero) E.property⟩
    let _ : MulAction Fˣ (ShortWeierstrass F) :=
      { smul := act
        one_smul := fun E => by change act 1 E = E; exact Subtype.ext (by simp [act])
        mul_smul := fun u v E => by
          change act (u*v) E = act u (act v E)
          exact Subtype.ext (by simp [act, mul_pow, mul_assoc]) }
    have act_eq (u : Fˣ) (E D : ShortWeierstrass F) :
        act u E = D ↔ u.val^4 * E.val.1 = D.val.1 ∧ u.val^6 * E.val.2 = D.val.2 := by
      constructor
      · intro h
        exact ⟨congrArg (fun x : ShortWeierstrass F => x.val.1) h,
          congrArg (fun x : ShortWeierstrass F => x.val.2) h⟩
      · exact fun h => Subtype.ext (Prod.ext h.1 h.2)
    let π : ShortWeierstrass F → EllipticModuli F := Quotient.mk _
    let w := ellipticClassAutCard F
    have fiber (C : EllipticModuli F) :
        Fintype.card {E // π E = C} * w C = q - 1 := by
      induction C using Quotient.inductionOn with
      | _ E =>
        have horb : Fintype.card {D // π D = π E} =
            Nat.card (MulAction.orbit Fˣ E) := by
          rw [← Nat.card_eq_fintype_card]
          apply Nat.card_congr
          apply Equiv.subtypeEquivRight
          intro D
          change Quotient.mk (ellipticIsoSetoid F) D = Quotient.mk _ E ↔ _
          rw [eq_comm, Quotient.eq, MulAction.mem_orbit_iff]
          change ellipticIso F E D ↔ ∃ u : Fˣ, act u E = D
          exact exists_congr fun u => by
            rw [act_eq]
            exact and_congr eq_comm eq_comm
        have hstab : w (π E) = Nat.card (MulAction.stabilizer Fˣ E) := by
          change ellipticAutCard F E = _
          unfold ellipticAutCard
          apply Nat.card_congr
          apply Equiv.subtypeEquivRight
          intro u
          change _ ↔ act u E = E
          exact (act_eq u E E).symm
        change Fintype.card {D // π D = π E} * w (π E) = _
        rw [horb, hstab, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card,
          MulAction.card_orbit_mul_card_stabilizer_eq_card_group, Fintype.card_units]
    clear act_eq
    constructor
    · have h4 : (4 : F) ≠ 0 := by rw [show (4 : F) = 2^2 by ring]; exact pow_ne_zero _ h2
      have h27 : (27 : F) ≠ 0 := by rw [show (27 : F) = 3^3 by ring]; exact pow_ne_zero _ h3
      let X := fun E : ShortWeierstrass F => E.val.1 = 0
      let Y := fun E : ShortWeierstrass F => E.val.2 = 0
      have nx (E : ShortWeierstrass F) (hy : Y E) : E.val.1 ≠ 0 := by
        intro hx
        unfold Y at hy
        exact E.property (by simp [hx, hy])
      have ny (E : ShortWeierstrass F) (hx : X E) : E.val.2 ≠ 0 := by
        intro hy
        exact nx E hy hx
      have sx : Fintype.card {E // X E} = q-1 := by
        rw [show q-1 = Fintype.card Fˣ by rw [Fintype.card_units]]
        exact Fintype.card_congr
          { toFun := fun E => Units.mk0 _ (ny E.val E.property)
            invFun := fun u => ⟨⟨(0,u.val), by simp [h27, u.ne_zero]⟩, rfl⟩
            left_inv := fun E => Subtype.ext (Subtype.ext (Prod.ext (Eq.symm E.property) rfl))
            right_inv := fun _ => Units.ext rfl }
      have sy : Fintype.card {E // Y E} = q-1 := by
        rw [show q-1 = Fintype.card Fˣ by rw [Fintype.card_units]]
        exact Fintype.card_congr
          { toFun := fun E => Units.mk0 _ (nx E.val E.property)
            invFun := fun u => ⟨⟨(u.val,0), by simp [h4, u.ne_zero]⟩, rfl⟩
            left_inv := fun E => Subtype.ext (Subtype.ext (Prod.ext rfl (Eq.symm E.property)))
            right_inv := fun _ => Units.ext rfl }
      let g := fun d : ℕ => Nat.gcd d (q-1)
      have aut (E : ShortWeierstrass F) (d : ℕ)
          (h : ∀ u : Fˣ, (u.val^4 * E.val.1 = E.val.1 ∧ u.val^6 * E.val.2 = E.val.2) ↔
            u.val^d = 1) : w (π E) = g d := by
        change ellipticAutCard F E = Nat.gcd d (Fintype.card F - 1)
        rw [Nat.gcd_comm, ← Fintype.card_units, ← Nat.card_eq_fintype_card,
          ← IsCyclic.card_powMonoidHom_ker]
        unfold ellipticAutCard
        apply Nat.card_congr
        apply Equiv.subtypeEquivRight
        intro u
        rw [h]
        change _ ↔ u^d = 1
        exact ⟨fun h => Units.ext h, fun h => congrArg Units.val h⟩
      have point (E : ShortWeierstrass F) :
          w (π E) + (if X E then 2 else 0) + (if Y E then 2 else 0) =
          2 + (if X E then g 6 else 0) + (if Y E then g 4 else 0) := by
        have cancel (a b : F) (hb : b ≠ 0) : a*b = b ↔ a = 1 :=
          ⟨fun h => mul_right_cancel₀ hb (h.trans (one_mul b).symm), fun h => by rw [h, one_mul]⟩
        by_cases hx : X E
        · have hy := ny E hx
          have he := aut E 6 (fun u => by rw [cancel _ _ hy, show E.val.1 = 0 from hx]; simp)
          simp [he, hx, show ¬ Y E from hy, add_comm]
        by_cases hy : Y E
        · have he := aut E 4 (fun u => by rw [cancel _ _ hx, show E.val.2 = 0 from hy]; simp)
          simp [he, hx, hy, add_comm]
        have he : w (π E) = g 2 := by
          apply aut
          intro u
          rw [cancel _ _ hx, cancel _ _ hy, show u.val^6 = u.val^4 * u.val^2 by ring]
          constructor
          · rintro ⟨h,hh⟩
            rwa [h, one_mul] at hh
          · intro h
            rw [show u.val^4 = (u.val^2)^2 by ring, h, one_pow, one_mul]
            exact ⟨rfl,rfl⟩
        have hg : g 2 = 2 := Nat.gcd_eq_left (by omega)
        simp [he, hg, hx, hy]
      have sums (P : ShortWeierstrass F → Prop) [DecidablePred P]
          [Fintype {E // P E}] (hp : Fintype.card {E // P E} = q-1) (a : ℕ) :
          (∑ E, if P E then a else 0) = (q-1)*a := by
        rw [Fintype.card_subtype] at hp
        rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, hp]
      have total : ∑ E, w (π E) = ellipticModuliCard F * (q-1) := by
        rw [← Fintype.sum_fiberwise' π w]
        simp only [Finset.sum_const, Finset.card_univ, smul_eq_mul, fiber,
          ellipticModuliCard, Nat.card_eq_fintype_card]
      have hh := Finset.sum_congr (rfl : (Finset.univ : Finset (ShortWeierstrass F)) = Finset.univ) (fun E _ => point E)
      simp only [Finset.sum_add_distrib, total, sums X sx, sums Y sy,
        Finset.sum_const, Finset.card_univ, size, smul_eq_mul] at hh
      have eq : ellipticModuliCard F + 4 = 2*q + g 4 + g 6 := by
        apply Nat.eq_of_mul_eq_mul_right (show 0 < q-1 by omega)
        calc
          _ = ellipticModuliCard F * (q-1) + (q-1)*2 + (q-1)*2 := by ring
          _ = q * (q-1) * 2 + (q-1)*g 6 + (q-1)*g 4 := hh
          _ = _ := by ring
      change ellipticModuliCard F = 2*q - 4 + g 4 + g 6
      omega
    · have mass (C : EllipticModuli F) :
          (1 : ℚ) / w C = (Fintype.card {E // π E = C} : ℚ) / (↑(q-1 : ℕ) : ℚ) := by
        have hp : (0 : ℚ) < ↑(q-1 : ℕ) := by exact_mod_cast (show 0 < q-1 by omega)
        have hw : w C ≠ 0 := by
          intro h
          have hh := fiber C
          rw [h, mul_zero] at hh
          omega
        rw [div_eq_div_iff (by exact_mod_cast hw) hp.ne', one_mul]
        exact_mod_cast (fiber C).symm
      change (∑ C, (1 : ℚ) / w C) = (q : ℚ)
      simp_rw [mass]
      rw [← Finset.sum_div, div_eq_iff (by exact_mod_cast (show q-1 ≠ 0 by omega))]
      have hs := Fintype.sum_fiberwise' π (fun _ => (1 : ℕ))
      simp [size] at hs
      exact_mod_cast hs
  have formula (F : Type) [Field F] [Fintype F] (h2 : (2 : F) ≠ 0) (h3 : (3 : F) ≠ 0) :
      ellipticModuliCard F =
        2 * Fintype.card F - 4 + Nat.gcd 4 (Fintype.card F - 1) +
          Nat.gcd 6 (Fintype.card F - 1) := by
    let _ : Finite (ShortWeierstrass F) := by unfold ShortWeierstrass; infer_instance
    let _ : Fintype (EllipticModuli F) := by unfold EllipticModuli; exact Fintype.ofFinite _
    exact (count F h2 h3).1
  refine ⟨formula, ?_, fun F _ _ _ h2 h3 => (count F h2 h3).2, ?_⟩
  · intro F _ _ h2 h3
    rw [formula F h2 h3, Nat.gcd_rec 4, Nat.gcd_rec 6]
    have hq : 1 < Fintype.card F := Fintype.one_lt_card
    generalize Fintype.card F = q at hq ⊢
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro h
      rw [show (q-1)%4 = 0 by omega, show (q-1)%6 = 0 by omega]
      norm_num
      omega
    · intro h
      rw [show (q-1)%4 = 0 by omega, show (q-1)%6 = 4 by omega]
      norm_num
      omega
    · intro h
      rw [show (q-1)%4 = 2 by omega, show (q-1)%6 = 0 by omega]
      norm_num
      omega
    · intro h
      rw [show (q-1)%4 = 2 by omega, show (q-1)%6 = 4 by omega]
      norm_num
      omega
  · intro F _ _
    have hc : (Fintype.card F : F) = 0 := by simp
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro h
      rw [h] at hc
      norm_num at hc
      have h2 : (2 : F) ≠ 0 := by
        intro he
        exact one_ne_zero (α := F) (by linear_combination hc - 2 * he)
      have h3 : (3 : F) ≠ 0 := by
        intro he
        exact one_ne_zero (α := F) (by linear_combination 2 * he - hc)
      rw [formula F h2 h3, h]
      decide
    · intro h
      rw [h] at hc
      norm_num at hc
      have h2 : (2 : F) ≠ 0 := by
        intro he
        exact one_ne_zero (α := F) (by linear_combination hc - 3 * he)
      have h3 : (3 : F) ≠ 0 := by
        intro he
        exact one_ne_zero (α := F) (by linear_combination hc - 2 * he)
      rw [formula F h2 h3, h]
      decide
    · intro h
      rw [h] at hc
      norm_num at hc
      have h2 : (2 : F) ≠ 0 := by
        intro he
        exact one_ne_zero (α := F) (by linear_combination hc - 5 * he)
      have h3 : (3 : F) ≠ 0 := by
        intro he
        exact one_ne_zero (α := F) (by linear_combination 4 * he - hc)
      rw [formula F h2 h3, h]
      decide
    · intro h
      rw [h] at hc
      norm_num at hc
      have h2 : (2 : F) ≠ 0 := by
        intro he
        exact one_ne_zero (α := F) (by linear_combination hc - 6 * he)
      have h3 : (3 : F) ≠ 0 := by
        intro he
        exact one_ne_zero (α := F) (by linear_combination hc - 4 * he)
      rw [formula F h2 h3, h]
      decide
