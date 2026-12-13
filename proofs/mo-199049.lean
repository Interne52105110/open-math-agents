import OMAStatements.S_mo_199049
import Mathlib

/-!
The identity and zero functions agree at zero. Equality of their germs
would make them agree on a punctured neighborhood as well.
-/

open OMA.S_mo_199049 Filter in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_199049.main) := by
  intro h
  let a : HolomorphicGermAtZero := ⟨↑(id : ℂ → ℂ), id, differentiable_id, rfl⟩
  let b : HolomorphicGermAtZero :=
    ⟨↑(fun _ : ℂ => (0 : ℂ)), _, differentiable_const _, rfl⟩
  have e : a = b := h.1 (show evalAtZero a = evalAtZero b from rfl)
  have he : (id : ℂ → ℂ) =ᶠ[nhds (0 : ℂ)] (fun _ => 0) :=
    Filter.Germ.coe_eq.mp (congrArg Subtype.val e)
  obtain ⟨x, hx, hn⟩ := ((he.filter_mono nhdsWithin_le_nhds).and
    (self_mem_nhdsWithin : ∀ᶠ x in nhdsWithin (0 : ℂ) {0}ᶜ, x ∈ ({0} : Set ℂ)ᶜ)).exists
  exact hn hx
