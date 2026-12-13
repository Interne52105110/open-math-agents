import OMAStatements.S_mo_283443
import Mathlib

/-!
Apply König’s cofinality bound and continuity of the omega function at limit ordinals. Successor cardinals are regular.
-/

open Cardinal Ordinal Order in
theorem OMA.solution : type_of% @OMA.S_mo_283443.main := by
  have h : ∀ κ : Cardinal.{0}, ℵ₀ ≤ κ → κ < ((2 : Cardinal.{0}) ^ κ).ord.cof :=
    fun _ hk => lt_cof_ord_power hk one_lt_two
  have e : (ℵ_ (ω : Ordinal.{0})).ord.cof = ℵ₀ := by
    rw [ord_aleph, cof_omega isSuccLimit_omega0, cof_omega0]
  refine ⟨h, ⟨e, ?_⟩, ?_⟩
  · intro he
    have ht := h ℵ₀ le_rfl
    rw [he, e] at ht
    exact lt_irrefl _ ht
  · intro κ hk
    rw [ord_aleph, cof_omega (isSuccLimit_ord (hk.trans (le_succ κ))),
      (isRegular_succ hk).cof_ord]
    exact ⟨rfl, lt_succ κ⟩
