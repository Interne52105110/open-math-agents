import OMAStatements.S_mo_426275
import Mathlib

/-!
Choose a singleton on every nonempty set. The same choice defeats each proposed first move.
-/

theorem OMA.solution : type_of% @OMA.S_mo_426275.main := by
  classical
  intro X
  let σ : Set X → Set X := fun A => if h : A.Nonempty then {h.choose} else ∅
  constructor
  · rintro ⟨A, h⟩
    apply h σ
    rcases A.eq_empty_or_nonempty with he | hn
    · exact Or.inl he
    · exact Or.inr ⟨hn.choose, hn.choose_spec, dif_pos hn⟩
  · intro _ 
    refine ⟨σ, fun A h => ⟨h.choose, ⟨h.choose_spec, dif_pos h⟩, ?_⟩⟩
    intro y hy
    exact Set.singleton_injective (hy.2.symm.trans (dif_pos h))
