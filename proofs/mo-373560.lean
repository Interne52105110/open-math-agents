import OMAStatements.S_mo_373560
import Mathlib

/-!
Rank-nullity propagates odd kernel dimension along the exact sequence since every free term has even dimension.
-/

open OMA.S_mo_373560 in
theorem OMA.solution : type_of% @OMA.S_mo_373560.main := by
  intro k _ r a d ha h0 hd
  have dim (m : ℕ) : Module.finrank k (FreeTerm k m) = m + m := by
    simp [FreeTerm, Module.finrank_prod]
  have base := a.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr ha, finrank_top, Module.finrank_self, dim] at base
  have step (n : ℕ) := (d n).finrank_range_add_finrank_ker
  have odd (n : ℕ) : Module.finrank k (LinearMap.ker (d n)) % 2 = 1 := by
    induction n with
    | zero =>
      have h := step 0
      rw [h0, dim] at h
      omega
    | succ n ih =>
      have h := step (n+1)
      rw [hd, dim] at h
      omega
  constructor
  · intro h
    rw [LinearMap.ker_eq_bot.mpr h, finrank_bot] at base
    omega
  · intro n h
    have H := odd n
    rw [LinearMap.ker_eq_bot.mpr h, finrank_bot] at H
    omega
