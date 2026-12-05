import OMAStatements.S_mo_371839
import Mathlib

/-!
An invertible differential at a point of the ball of dimension `d` is a linear equivalence between
the coordinate spaces of dimensions `d` and `n`, so `d = n`. The first piece gives `0 = n` and the
second gives `1 = n`, which is impossible.
-/

theorem OMA.solution : type_of% @OMA.S_mo_371839.main := by
  rintro K _ _ _ ⟨n, f, h0, h1⟩
  obtain ⟨_, L0, _, _⟩ :=
    h0 (⟨0, norm_zero.trans_le zero_le_one⟩ : {x : OMA.S_mo_371839.Coord K 0 // ‖x‖ ≤ 1})
  obtain ⟨_, L1, _, _⟩ :=
    h1 (⟨0, norm_zero.trans_le zero_le_one⟩ : {x : OMA.S_mo_371839.Coord K 1 // ‖x‖ ≤ 1})
  have e0 := L0.toLinearEquiv.finrank_eq
  have e1 := L1.toLinearEquiv.finrank_eq
  rw [Module.finrank_fin_fun, Module.finrank_fin_fun] at e0 e1
  omega
