import OMAStatements.S_mo_157543
import Mathlib

/-!
Use the additive group laws to cancel the coboundary terms.
The trivial action on two points gives a nonzero cocycle with zero coboundaries.
-/

open OMA.S_mo_157543 in
theorem OMA.solution : type_of% @OMA.S_mo_157543.main := by
  let groupOf (A : AbGroup) : AddCommGroup A.Carrier := by
    let _ : Zero A.Carrier := ⟨A.zero⟩
    let _ : Add A.Carrier := ⟨A.add⟩
    let _ : Neg A.Carrier := ⟨A.neg⟩
    exact
      { add := A.add
        neg := A.neg
        zero := A.zero
        add_assoc := A.add_assoc
        add_comm := A.add_comm
        zero_add := A.zero_add
        add_zero := fun x => (A.add_comm x A.zero).trans (A.zero_add x)
        neg_add_cancel := fun x => (A.add_comm _ _).trans (A.add_neg_cancel x)
        nsmul := nsmulRec
        zsmul := zsmulRec }
  refine ⟨?_, ?_, ?_⟩
  · intro Q A φ h
    let _ := groupOf A
    have hz (x) : φ x x = 0 := h x
    have eq (x y z) : coboundary2 Q A φ x y z =
        φ x z + -φ (Q.act x y) z + (-φ x y + φ (Q.act x z) (Q.act y z)) := rfl
    constructor
    · intro x y
      rw [eq, Q.idem, hz, hz]
      change _ = (0 : A.Carrier)
      abel
    · intro x y
      rw [eq, Q.idem]
      change _ = (0 : A.Carrier)
      abel
    · intro p q r s
      have add (a b) : A.add a b = a + b := rfl
      simp only [add, eq, ← Q.self_distrib]
      abel
  · intro Q A θ h
    have neg0 : A.neg A.zero = A.zero :=
      (A.zero_add _).symm.trans (A.add_neg_cancel _)
    refine ⟨?_, ?_, ?_⟩
    · intro p q r s rest
      simp only [boltzmannWeight, if_true, ← A.add_assoc, h.cocycle]
    · intro x y s rest
      cases s <;> simp [boltzmannWeight, h.degen_left, h.degen_right, neg0, A.zero_add]
    · intro pts hn
      cases pts with
      | nil => exact (hn rfl).elim
      | cons => simp
  · let Q : Quandle := ⟨Bool, fun x _ => x, fun x _ => x, fun _ => rfl,
      fun _ _ => rfl, fun _ _ => rfl, fun _ _ _ => rfl⟩
    let A : AbGroup := ⟨ℤ,0,(· + ·),Neg.neg,add_assoc,add_comm,zero_add,add_neg_cancel⟩
    let θ : Bool → Bool → Bool → ℤ := fun x y z => if x = y ∨ y = z then 0 else 1
    have van (φ : Q.Carrier → Q.Carrier → A.Carrier) :
        coboundary2 Q A φ false true false = A.zero := by
      change (φ false false : ℤ) + -(φ false false : ℤ) + (-(φ false true : ℤ) + (φ false true : ℤ)) = 0
      abel
    refine ⟨Q,A,θ,[(false,true,false,true)], ⟨?_, ?_, ?_⟩, ?_, ?_, ?_⟩
    · intro x y
      change θ x x y = 0
      simp [θ]
    · intro x y
      change θ x y y = 0
      simp [θ]
    · intro p q r s
      change θ p r s + θ p q s + θ p q r = θ p r s + θ p q s + θ p q r
      rfl
    · exact one_ne_zero (α := ℤ)
    · intro φ _
      change A.add (coboundary2 Q A φ false true false) A.zero = A.zero
      rw [van, A.zero_add]
    · rintro ⟨φ,_,he⟩
      exact zero_ne_one (α := ℤ) ((van φ).symm.trans (he false true false))
