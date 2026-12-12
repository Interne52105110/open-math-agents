import OMAStatements.S_mo_142304
import Mathlib

/-!
Use cancellation by the epimorphism and the cokernel property of an exact pair.
-/

open CategoryTheory in
theorem OMA.solution : type_of% @OMA.S_mo_142304.main := by
  intro C _ _ S h _ B
  refine ⟨fun _ _ e => (cancel_epi S.g).mp e, ?_⟩
  intro k
  refine ⟨fun hk => h.desc' k hk, ?_⟩
  rintro ⟨u, rfl⟩
  rw [← Category.assoc, S.zero, Limits.zero_comp]
