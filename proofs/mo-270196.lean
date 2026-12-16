import OMAStatements.S_mo_270196
import Mathlib

/-!
Pair against arbitrary classes and combine Cartan with Wu. Exactness then detects lifts.
For projective space the parity of the boundary decides which reductions vanish.
-/

open OMA.S_mo_270196 in
theorem OMA.solution : type_of% @OMA.S_mo_270196.main := by
  have formula : ∀ (n : ℕ) (A : PoincareDualityData n) (j k : ℕ)
      (h : j + (k + 1) = n) (h' : (j + 1) + k = n) (u : A.H_2_coh k),
      A.sq1H j (A.pd h' u) = A.pd h (A.sq1 k u + A.cup (Nat.add_comm 1 k) A.w1 u) := by
    intro n A j k h h' u
    subst n
    apply A.kronecker_nondeg
    intro v
    change A.kronecker j v (A.redH j (A.bockH j _)) = _
    rw [A.kronecker_bock, A.kronecker_pd, A.kronecker_pd, map_add, map_add]
    have e := A.wu_formula (m := j + k) rfl (A.cup rfl v u)
    change A.evalFund (A.redC _ (A.bockC _ (A.cup rfl v u))) = _ at e
    have d := (congrArg A.evalFund (A.cartan_sq1 v u)).symm.trans e
    have assoc := A.cup_assoc (rfl : j + k = j + k)
      (by omega : j + k + 1 = j + (k + 1)) (rfl : k + 1 = k + 1) rfl v u A.w1
    have comm := A.cup_comm (by omega : 1 + (j + k) = j + (k + 1))
      (by omega : j + k + 1 = j + (k + 1)) A.w1 (A.cup rfl v u)
    rw [map_add, comm, assoc, A.cup_comm (rfl : k + 1 = k + 1) (Nat.add_comm 1 k) u A.w1] at d
    unfold PoincareDualityData.sq1
    rw [AddMonoidHom.comp_apply, ← d]
    have cancel (a b : ZMod 2) : a = b + (a + b) := by
      have z : b + b = 0 := by
        rw [← two_mul, show (2 : ZMod 2) = 0 from rfl, zero_mul]
      rw [add_left_comm b a b, z, add_zero]
    exact cancel _ _
  have crit (n : ℕ) (A : PoincareDualityData n) (j k : ℕ) (h' : (j + 1) + k = n)
      (x : A.H_Z_coh k) :
      A.redH j (A.bockH j (A.pd h' (A.redC k x))) = 0 ↔
        A.cup (Nat.add_comm 1 k) A.w1 (A.redC k x) = 0 := by
    have e := formula n A j k (by omega) h' (A.redC k x)
    have z := (A.exact_red_bockC k (A.redC k x)).2 ⟨x, rfl⟩
    unfold PoincareDualityData.sq1H PoincareDualityData.sq1 at e
    rw [AddMonoidHom.comp_apply, AddMonoidHom.comp_apply, z, map_zero, zero_add] at e
    rw [e, map_eq_zero_iff _ (A.pd (by omega : j + (k + 1) = n)).injective]
  have necessary (n : ℕ) (A : PoincareDualityData n) (j k : ℕ) (h' : (j + 1) + k = n)
      (ha : AlmostPoincareDuality A (j + 1) k h') (x : A.H_Z_coh k) :
      A.cup (Nat.add_comm 1 k) A.w1 (A.redC k x) = 0 := by
    apply (crit n A j k h' x).1
    obtain ⟨a, ha'⟩ := ha x
    rw [(A.exact_red_bockH j _).2 ⟨a, ha'.symm⟩, map_zero]
  refine ⟨formula, necessary, ?_, ?_, ?_, ?_, ?_⟩
  · intro n A j k h ht x
    obtain ⟨a, ha⟩ := (A.exact_red_bockH j (A.pd h (A.redC k x))).1
      (ht _ ((A.exact_bock_twoH j _).1 ⟨_, rfl⟩))
    exact ⟨a, ha.symm⟩
  · intro n A j k h ht
    refine ⟨necessary n A j k h, ?_⟩
    intro hw x
    obtain ⟨b, hb⟩ := (A.exact_two_redH j _).1 ((crit n A j k h x).2 (hw x))
    have z := ht b (by rw [hb]; exact (A.exact_bock_twoH j _).1 ⟨_, rfl⟩)
    obtain ⟨a, ha⟩ := (A.exact_red_bockH j _).1 (hb.symm.trans z)
    exact ⟨a, ha.symm⟩
  · intro n A j k h D hd x
    exact ⟨D x, (hd x).symm⟩
  · intro n A j h ha
    obtain ⟨x, hx⟩ := A.unit0_lift
    have e := necessary n A j 0 h ha x
    rwa [hx, A.cup_w1_unit0] at e
  · intro m hm
    refine ⟨?_, ?_, ?_⟩
    · intro k x
      unfold rpBoundary
      split_ifs <;> omega
    · intro k x
      unfold rpCoboundary rpBoundary
      split_ifs <;> omega
    intro k hk
    constructor
    · intro hl
      by_contra hn
      let x : rpCocycles m k := ⟨1, by unfold rpCoboundary rpBoundary; split <;> omega⟩
      obtain ⟨a, ha⟩ := hl (Quotient.mk (rpCohomSetoid m k) x)
      obtain ⟨y, rfl⟩ := Quotient.exists_rep a
      have hy := y.property
      unfold rpBoundary at hy
      rw [if_pos (by omega)] at hy
      change ((1 : ℤ) : ZMod 2) = (y.val : ZMod 2) at ha
      rw [show y.val = 0 by omega, Int.cast_zero, Int.cast_one] at ha
      exact one_ne_zero ha
    · intro he x
      obtain ⟨y, rfl⟩ := Quotient.exists_rep x
      refine ⟨Quotient.mk (rpHomSetoid m (2 * m - k)) ⟨y.val, ?_⟩, rfl⟩
      unfold rpBoundary
      rw [if_neg (by omega)]
