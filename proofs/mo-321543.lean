import OMAStatements.S_mo_321543
import Mathlib

/-!
The continuum exceeds every finite aleph and has uncountable cofinality. The normal beth sequence gives a singular strong limit at omega.
-/

open Cardinal Ordinal Order in
theorem OMA.solution : type_of% @OMA.S_mo_321543.main := by
  intro h
  have lim := (h ℵ₀ le_rfl).mp isSuccLimit_aleph0
  constructor
  · have hn (n : ℕ) : ℵ_ (n : Ordinal.{0}) < 2 ^ ℵ₀ := by
      induction n with
      | zero => rw [Nat.cast_zero, aleph_zero]; exact cantor _
      | succ n ih => rw [Nat.cast_succ, ← succ_aleph]; exact lim.succ_lt ih
    have le : ℵ_ (ω : Ordinal.{0}) ≤ 2 ^ ℵ₀ := by
      rw [aleph_limit isSuccLimit_omega0]
      apply ciSup_le'
      intro i
      obtain ⟨n, en⟩ := lt_omega0.mp i.property
      rw [en]
      exact (hn n).le
    apply le.lt_of_ne
    intro he
    have ht := lt_cof_ord_power (a := ℵ₀) le_rfl (b := 2) one_lt_two
    rw [← he, ord_aleph, cof_omega isSuccLimit_omega0, cof_omega0] at ht
    exact lt_irrefl _ ht
  · have hs : IsStrongLimit (ℶ_ (ω : Ordinal.{0})) :=
      isStrongLimit_beth.mpr isSuccLimit_omega0.isSuccPrelimit
    refine ⟨_, hs, ⟨aleph0_le_beth _, ?_⟩,
      ((h _ (aleph0_le_beth _)).mp hs.isSuccLimit).succ_lt (cantor _)⟩
    have he : (ℶ_ (ω : Ordinal.{0})).ord.cof = ℵ₀ :=
      (cof_map_of_isNormal (isNormal_ord.comp isNormal_beth) isSuccLimit_omega0).trans cof_omega0
    rw [he]
    exact ((aleph0_lt_aleph.mpr omega0_pos).trans_le (aleph_le_beth _)).ne
