import OMAStatements.S_mo_302055
import Mathlib

/-!
Part 1: ℕ × Circle is a noncompact space (ℕ is noncompact, Circle is nonempty).
Part 2: the indicator of {0} × Circle is a continuous projection with compact support.
-/

theorem OMA.solution : type_of% @OMA.S_mo_302055.main := by
  refine ⟨noncompact_univ _, ?_⟩
  let q : C(ℕ, ℂ) := ⟨fun n => if n = 0 then 1 else 0, continuous_of_discreteTopology⟩
  let p : C(ℕ × Circle, ℂ) := q.comp ⟨Prod.fst, continuous_fst⟩
  have hp : ∀ x : ℕ × Circle, p x = if x.1 = 0 then 1 else 0 := fun _ => rfl
  refine ⟨p, ?_, ?_, ?_, ?_⟩
  · refine HasCompactSupport.intro (isCompact_singleton.prod isCompact_univ :
      IsCompact (({0} : Set ℕ) ×ˢ (Set.univ : Set Circle))) fun x hx => ?_
    have h1 : x.1 ≠ 0 := fun h => hx ⟨h, Set.mem_univ _⟩
    rw [hp, if_neg h1]
  · intro h
    have := DFunLike.congr_fun h (0, 1)
    rw [hp, if_pos rfl] at this
    exact one_ne_zero this
  · ext x
    rw [ContinuousMap.mul_apply, hp]
    split_ifs <;> simp
  · ext x
    rw [ContinuousMap.star_apply, hp]
    split_ifs <;> simp
