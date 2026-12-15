import OMAStatements.S_mo_281899
import Mathlib

/-!
Transport fixed points by equivariance and compare the valuations by cases.
The affine action laws and its stabilizers reduce to integer arithmetic.
-/

open OMA.S_mo_281899 in
theorem OMA.solution : type_of% @OMA.S_mo_281899.main := by
  refine ⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ?_, ?_⟩
  · intro _ _ _ _ A B f F h
    refine ⟨fun x g hx => (h g x).symm.trans (congrArg F hx), ?_, ?_⟩
    · rintro S g hg _ ⟨x, hx, rfl⟩
      exact (h g x).symm.trans (congrArg F (hg x hx))
    · exact fun _ _ _ hs hg x hx => hg x (hs x hx)
  · intro _ _ _ _ _ _ A B C f g F G hf hg a x
    exact (congrArg G (hf a x)).trans (hg _ _)
  · intro _ _ _ _ _ _ A B f F k l a b u h hu hk x g hg
    exact ⟨(h g x).symm.trans (congrArg F hg.1),
      (hk g).trans ((congrArg u hg.2).trans hu)⟩
  · intro U V r
    refine ⟨?_, V.val_add_ge r, ?_⟩
    · rw [mpSub, V.val_zero]
      trivial
    · intro u hu
      rw [mpSub, V.val_neg]
      exact hu
  · intro U V r s u hrs
    unfold mpSub
    cases V.val u with
    | none => exact id
    | some a => exact fun h => le_trans hrs (show s ≤ a from h)
  · intro U W V T f r u h
    specialize h u
    unfold mpSub
    revert h
    cases V.val u <;> cases T.val (f u) <;> simp [leVal]
    omega
  · let W : BuildingAction (Int × Bool) Int := {
      one := (0, false)
      mul := affMul
      inv := affInv
      act := affAct
      mul_assoc := by
        rintro ⟨x, a⟩ ⟨y, b⟩ ⟨z, c⟩
        cases a <;> cases b <;> cases c <;> simp [affMul] <;> omega
      one_mul := by rintro ⟨x, b⟩; simp [affMul]
      mul_left_inv := by rintro ⟨x, b⟩; cases b <;> simp [affMul, affInv]
      act_one := by intro x; simp [affAct]
      act_mul := by
        rintro ⟨x, a⟩ ⟨y, b⟩ z
        cases a <;> cases b <;> simp [affAct, affMul] <;> omega }
    refine ⟨W, rfl, rfl, rfl, rfl, ?_, ?_, ⟨rfl, fun _ _ => rfl, fun _ => rfl⟩,
      fun _ _ => rfl⟩
    · rintro ⟨x, b⟩
      cases b <;> simp [ptStab, W, affAct]
    · rintro ⟨x, b⟩
      constructor
      · intro h
        have h0 := h 0 (Or.inl rfl)
        have h1 := h 1 (Or.inr rfl)
        cases b <;> simp [W, affAct] at h0 h1 ⊢ <;> omega
      · intro h
        rw [h]
        exact fun x _ => W.act_one x
  · intro _ _ _ _ _ A B f F c h
    exact ⟨fun g x => Prod.ext (h g x) rfl,
      fun y g => ⟨fun e => congrArg Prod.fst e, fun e => Prod.ext e rfl⟩⟩
