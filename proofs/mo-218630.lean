import OMAStatements.S_mo_218630
import Mathlib

/-!
Injectivity of the configuration recovers the inverse permutation
coordinatewise. Thus the orbit has the cardinality of the permutation group.
-/

open OMA.S_mo_218630 in
theorem OMA.solution : type_of% @OMA.S_mo_218630.main := by
  intro M k
  have inj (x : Conf M k) : Function.Injective (fun σ => permAct σ x) := by
    intro σ τ e
    apply inv_injective
    apply Equiv.ext
    intro i
    exact x.property (congrFun (congrArg Subtype.val e) i)
  refine ⟨fun _ => rfl, fun _ _ _ => rfl, fun σ x e => (inj x) (show permAct σ x = permAct 1 x from e), ?_⟩
  intro x
  rw [Nat.card_range_of_injective (inj x), Nat.card_eq_fintype_card,
    Fintype.card_perm, Fintype.card_fin]
