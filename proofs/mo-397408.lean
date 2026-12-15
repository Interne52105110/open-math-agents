import OMAStatements.S_mo_397408
import Mathlib

/-!
Even translations preserve the prefix exactly when the permutation does.
A transposition detects every interior cut. Count the prefix by induction.
-/

open OMA.S_mo_397408 in
theorem OMA.solution : type_of% @OMA.S_mo_397408.main := by
  have stab (m) (t : Fin (m+1)) (w : SignedPerm m) :
      (∃ g : AffineWeylElem m, g.linear = w ∧ g.act (alcoveVertex m t) = alcoveVertex m t) ↔
      PreservesPrefix t w := by
    constructor
    · rintro ⟨⟨s,w⟩, rfl, h⟩ i
      have e := congrFun h (w.toFun i)
      simp only [AffineWeylElem.act, SignedPerm.act, w.left_inv, alcoveVertex] at e
      change (w.toFun i).val < t.val ↔ i.val < t.val
      split_ifs at e <;> omega
    · intro h
      refine ⟨⟨fun i => if w.sign i then alcoveVertex m t i else 0, w⟩, rfl, ?_⟩
      funext i
      have e := h (w.invFun i)
      rw [w.right_inv] at e
      simp only [AffineWeylElem.act, SignedPerm.act, alcoveVertex, ← e]
      split_ifs <;> omega
  have ends (m) (t : Fin (m+1)) :
      (IsSpecialVertex m (alcoveVertex m t) ↔ t.val = 0 ∨ t.val = m) ∧
      (HasFullWeylStabilizer m (alcoveVertex m t) ↔ t.val = 0 ∨ t.val = m) := by
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
    · intro h
      by_contra hn
      have e := (h ⟨0, by omega⟩ ⟨t.val, by omega⟩ (by change 0 < t.val; omega)).1
      simp [alcoveVertex, show 0 < t.val by omega] at e
    · intro h i j _
      unfold alcoveVertex
      split_ifs <;> omega
    · intro h
      by_contra hn
      let i : Fin m := ⟨0, by omega⟩
      let j : Fin m := ⟨t.val, by omega⟩
      let w : SignedPerm m := ⟨Equiv.swap i j, (Equiv.swap i j).symm,
        (Equiv.swap i j).left_inv, (Equiv.swap i j).right_inv, fun _ => false⟩
      have e := (stab m t w).mp (h w) i
      have a := e.mpr (by change 0 < t.val; omega)
      change ((Equiv.swap i j) i).val < t.val at a
      rw [Equiv.swap_apply_left] at a
      exact (lt_irrefl t.val) a
    · intro h w
      apply (stab m t w).mpr
      intro i
      omega
  refine ⟨ends, ?_, stab, ?_, ?_, ?_, ?_⟩
  · intro m t
    constructor
    · intro h
      by_contra hn
      have e := h.2 ⟨0, by omega⟩
      simp [alcoveVertex, Nat.pos_of_ne_zero hn] at e
    · intro h
      exact ⟨(ends m t).1.mpr (.inl h), by simp [alcoveVertex, h]⟩
  · intro m t a b
    rw [(ends m t).1, (ends m t).2]
    omega
  · intro m t
    refine ⟨?_, ?_, ?_⟩
    · simp [LatticeProfile.IsParahoricChain, LatticeProfile.dual, stdLattice]
      grind
    · have aux (n : ℕ) : sumFin n (fun i => if i.val < t.val then 2 else 0) =
          2 * (min n t.val : ℕ) := by
        induction n with
        | zero => simp [sumFin]
        | succ n ih =>
          simp only [sumFin, Fin.val_castSucc, ih]
          split <;> omega
      simp only [quotientDualDim, stdLattice, LatticeProfile.dual, neg_zero, sub_zero, zero_add,
        sub_neg_eq_add, ← two_mul, mul_ite, mul_one, mul_zero, aux]
      omega
    · constructor
      · intro h
        by_contra hn
        have e := congrArg (fun L : LatticeProfile m => L.posVal ⟨0, by omega⟩) h
        simp [stdLattice, LatticeProfile.dual, Nat.pos_of_ne_zero hn] at e
      · intro h
        simp [LatticeProfile.IsSelfDual, LatticeProfile.dual, stdLattice, h]
  · intro m t z
    rw [← (ends m t).2]
    simp [HasFullWeylStabilizerGU, AffineWeylElem.actGU, HasFullWeylStabilizer]
  · intro m c d h
    push_cast at h
    exact ⟨d - m*c, by linear_combination h⟩
