import OMAStatements.S_arxiv_2407_02734
import Mathlib

/-!
Use the inverse and distributivity laws for the abstract action.
Evaluate the two finite tables on all inputs.
-/

open OMA.S_arxiv_2407_02734 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2407_02734.main := by
  refine ⟨?_, ⟨?_, by decide⟩, ?_, ?_, ?_, by decide⟩
  · rintro Q op inv ⟨_, h, g, d⟩
    refine ⟨?_, ?_, ?_, ?_, ?_, fun _ => rfl, fun _ => rfl, fun _ => rfl,
      fun _ => rfl, fun _ => rfl, fun _ => rfl⟩
    · intro t
      simp [sigma1Inv, sigma1, h]
    · intro t
      simp [sigma1Inv, sigma1, g]
    · intro t
      simp [sigma2Inv, sigma2, h]
    · intro t
      simp [sigma2Inv, sigma2, g]
    · intro t
      exact congrArg (fun z => (z, op t.2.1 t.1, t.1)) (d t.2.2 t.2.1 t.1).symm
  · refine ⟨?_, ?_, ?_, ?_⟩
    · intro x; cases x <;> rfl
    · intro x y; cases x <;> cases y <;> rfl
    · intro x y; cases x <;> cases y <;> rfl
    · intro x y z; cases x <;> cases y <;> cases z <;> rfl
  · refine ⟨?_, ?_, ?_, ?_⟩
    · intro x; cases x <;> rfl
    · intro x y; cases x <;> cases y <;> rfl
    · intro x y; cases x <;> cases y <;> rfl
    · intro x y z; cases x <;> cases y <;> cases z <;> rfl
  · rintro ⟨x,y,z⟩
    cases x <;> cases y <;> cases z <;> rfl
  · rintro ⟨x,y,z⟩
    cases x <;> cases y <;> cases z <;> rfl
