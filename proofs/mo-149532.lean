import OMAStatements.S_mo_149532
import Mathlib

/-!
Condition on the least point of each nonempty set in a fixed well-order. Nested sets that contain the same least point select it consistently.
-/

theorem OMA.solution : type_of% @OMA.S_mo_149532.main := by
  classical
  intro Ω hΩ
  obtain ⟨ord, wf⟩ := exists_wellFoundedLT Ω
  let pick (A : Set Ω) := if h : A.Nonempty then wellFounded_lt.min A h else hΩ.some
  have mem {A : Set Ω} (h : A.Nonempty) : pick A ∈ A := by
    rw [show pick A = wellFounded_lt.min A h from dif_pos h]
    exact wellFounded_lt.min_mem A h
  have least {A : Set Ω} {x : Ω} (h : x ∈ A) : pick A ≤ x := by
    rw [show pick A = wellFounded_lt.min A ⟨x, h⟩ from dif_pos _]
    exact wellFounded_lt.min_le h
  refine ⟨fun X A => if pick A ∈ X then 1 else 0, ?_, ?_⟩
  · intro A h
    refine ⟨fun X => by by_cases hx : pick A ∈ X <;> simp [hx], by simp, if_pos (mem h), by simp, ?_⟩
    intro X Y hd
    by_cases hx : pick A ∈ X
    · simp [hx, Set.disjoint_left.mp hd hx]
    · simp [hx]
  · intro A B C hab hbc hb hc
    by_cases h : pick C ∈ B
    · have e : pick B = pick C := le_antisymm (least h) (least (hbc (mem hb)))
      simp [e, h]
    · have ha : pick C ∉ A := fun hx => h (hab hx)
      simp [h, ha]
