import OMAStatements.S_mo_414270
import Mathlib

/-!
The statement is false as formalised: the classifier fields `isADE`,
`isMinimalResolution` and `isPlumbing` are arbitrary propositions, so we may take
them all to be `True` with `Vt = Unit` and `N = Empty`. A homeomorphism
`Unit ≃ₜ Empty` would send `()` into the empty type.
-/

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_414270.main) := by
  intro h
  obtain ⟨f, -⟩ := (h (⟨fun _ => ∅, fun _ => ∅, fun _ x => x, fun _ x => x, fun _ => rfl,
    fun _ _ _ => rfl, fun _ => rfl, fun _ _ _ => rfl, fun _ _ hx => hx, fun _ _ hx => hx,
    True, True, True⟩ : OMA.S_mo_414270.AdePlumbingData Unit Empty Unit Unit)
    trivial trivial trivial).1
  exact (f ()).elim
