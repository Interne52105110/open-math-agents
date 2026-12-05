import OMAStatements.S_mo_309712
import Mathlib

/-!
(A) With values in `NNReal`, a semivaluation is exactly the data of an absolute value: build the
`AbsoluteValue` from the four axioms, and conversely read them off from the absolute value.
(B) On a linearly ordered commutative group with zero, `max` as addition and the given multiplication
form a commutative semiring (multiplication is monotone, so it distributes over `max`), which is an
ordered semiring. For it, the triangle inequality is the ultrametric inequality, so semivaluations are
exactly valuations with trivial support, and `Valuation.map_add_of_distinct_val` gives the last claim.
-/

theorem OMA.solution : type_of% @OMA.S_mo_309712.main := by
  refine ⟨fun R _ v => ?_, fun G _ => ?_⟩
  · constructor
    · rintro ⟨h1, hm, h0, ha⟩
      let a : AbsoluteValue R NNReal :=
        { toFun := v
          map_mul' := hm
          nonneg' := fun _ => zero_le
          eq_zero' := h0
          add_le' := ha }
      exact ⟨a, h1, fun _ => rfl⟩
    · rintro ⟨a, ha1, hav⟩
      unfold OMA.S_mo_309712.IsSemival
      refine ⟨?_, ?_, ?_, ?_⟩
      · rw [← hav]
        exact ha1
      · intro x y
        rw [← hav, ← hav, ← hav]
        exact map_mul a x y
      · intro x
        rw [← hav]
        exact a.eq_zero' x
      · intro x y
        rw [← hav, ← hav, ← hav]
        exact a.add_le x y
  let s : CommSemiring G :=
    { add := max
      add_assoc := fun a b c => max_assoc a b c
      zero := 0
      zero_add := fun _ => max_eq_right zero_le
      add_zero := fun _ => max_eq_left zero_le
      add_comm := fun a b => max_comm a b
      nsmul := fun n x => if n = 0 then 0 else x
      nsmul_zero := fun _ => if_pos rfl
      nsmul_succ := fun n x => by
        show (if n + 1 = 0 then (0 : G) else x) = max (if n = 0 then (0 : G) else x) x
        rw [if_neg n.succ_ne_zero]
        split_ifs
        · exact (max_eq_right zero_le).symm
        · exact (max_self x).symm
      npow := fun n x => x ^ n
      npow_zero := pow_zero
      npow_succ := fun n x => pow_succ x n
      mul := (· * ·)
      left_distrib := fun a b c => by
        show a * max b c = max (a * b) (a * c)
        exact Monotone.map_max (f := fun x => a * x) (fun _ _ h => mul_le_mul_right h a)
      right_distrib := fun a b c => by
        show max a b * c = max (a * c) (b * c)
        exact Monotone.map_max (f := fun x => x * c) (fun _ _ h => mul_le_mul_left h c)
      zero_mul := zero_mul
      mul_zero := mul_zero
      mul_assoc := mul_assoc
      one := 1
      one_mul := one_mul
      mul_one := mul_one
      mul_comm := mul_comm }
  have hord : @IsOrderedRing G s.toSemiring _ :=
    { add_le_add_left := fun _ _ h _ => max_le_max h le_rfl
      zero_le_one := zero_le
      mul_le_mul_of_nonneg_left := fun a _ _ _ h => mul_le_mul_right h a
      mul_le_mul_of_nonneg_right := fun a _ _ _ h => mul_le_mul_left h a }
  refine ⟨s, fun _ _ => rfl, fun _ _ => rfl, rfl, rfl, hord, fun R _ v => ?_⟩
  have key : @OMA.S_mo_309712.IsSemival R G _ s _ v ↔ (v 1 = 1 ∧ (∀ x y, v (x * y) = v x * v y) ∧
      (∀ x, v x = 0 ↔ x = 0) ∧ ∀ x y, v (x + y) ≤ max (v x) (v y)) := Iff.rfl
  refine ⟨⟨fun hs => ?_, fun ⟨a, hav, ha0⟩ => key.mpr ⟨?_, ?_, ?_, ?_⟩⟩, fun hs x y hxy => ?_⟩
  · obtain ⟨h1, hm, h0, ha⟩ := key.mp hs
    let a : Valuation R G :=
      { toFun := v
        map_zero' := (h0 0).mpr rfl
        map_one' := h1
        map_mul' := hm
        map_add_le_max' := ha }
    exact ⟨a, fun _ => rfl, h0⟩
  · rw [← hav]
    exact a.map_one
  · intro x y
    rw [← hav, ← hav, ← hav]
    exact a.map_mul x y
  · intro x
    rw [← hav]
    exact ha0 x
  · intro x y
    rw [← hav, ← hav, ← hav]
    exact a.map_add x y
  · obtain ⟨h1, hm, h0, ha⟩ := key.mp hs
    let a : Valuation R G :=
      { toFun := v
        map_zero' := (h0 0).mpr rfl
        map_one' := h1
        map_mul' := hm
        map_add_le_max' := ha }
    exact a.map_add_of_distinct_val hxy
