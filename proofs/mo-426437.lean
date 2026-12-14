import OMAStatements.S_mo_426437
import Mathlib

/-!
The real components of principal divisors form a countable set.
Choose a nonzero real outside it and compare with zero.
-/

open OMA.S_mo_426437 in
theorem OMA.solution : type_of% @OMA.S_mo_426437.main := by
  have : Countable ℚˣ := Function.Injective.countable (f := fun u : ℚˣ => u.val)
    (fun _ _ h => Units.ext h)
  let S := Set.range (fun f : ℚˣ => (principal f).2) ∪ ({0} : Set ℝ)
  have hc : S.Countable := (Set.countable_range _).union (Set.countable_singleton _)
  have hex : ∃ g : ℝ, g ∉ S := by
    by_contra! h
    exact Set.not_countable_univ (hc.mono fun x _ => h x)
  obtain ⟨g, hg⟩ := hex
  refine ⟨0, g, 0, fun h => hg (Or.inr h), ?_⟩
  rintro ⟨f, hf⟩
  apply hg
  left
  refine ⟨f, ?_⟩
  have he : g - 0 = (principal f).2 := congrArg Prod.snd hf
  exact he.symm.trans (sub_zero g)
