import OMAStatements.S_mo_298846
import Mathlib

/-!
Lift through the inverse on covers and use the commuting square.
Surjectivity tests every kernel element. The pair (0,1) misses the diagonal.
-/

open OMA.S_mo_298846 in
theorem OMA.solution : type_of% @OMA.S_mo_298846.main := by
  have lift : ∀ (D : IsogenyCompletionDiagram) (z : D.barCover.Carrier),
      snakeMap D z = D.hatQuot.one ↔
      ∃ x, D.piHat.toFun x = D.hatQuot.one ∧ D.pCover.toFun x = z := by
    intro D z
    constructor
    · exact fun h => ⟨_, h, D.pCover_right_inv z⟩
    · rintro ⟨x, hx, rfl⟩
      unfold snakeMap
      rw [D.pCover_left_inv, hx]
  have comm : ∀ (D : IsogenyCompletionDiagram) (z : D.barCover.Carrier),
      D.piBar.toFun z = D.barQuot.one → inCongruenceKernel D (snakeMap D z) := by
    intro D z hz
    unfold inCongruenceKernel snakeMap
    rw [D.comm, D.pCover_right_inv, hz]
  refine ⟨?_, lift, ?_, ?_⟩
  · intro D z w hz
    refine ⟨comm D z hz, ?_⟩
    unfold snakeMap
    rw [D.pCoverInv.map_mul, D.piHat.map_mul]
  · intro D sur
    constructor
    · exact fun h z hz => (lift D z).mp (h _ (comm D z hz))
    · intro h g hg
      obtain ⟨x, rfl⟩ := sur g
      have e := (lift D _).mpr (h (D.pCover.toFun x) ((D.comm x).symm.trans hg))
      unfold snakeMap at e
      rwa [D.pCover_left_inv] at e
  · intro n hn
    refine ⟨(⟨0, by omega⟩, ⟨1, by omega⟩), fun x h => ?_⟩
    have a : x.val = 0 := congrArg (fun p : Fin n × Fin n => p.1.val) h
    have b : x.val = 1 := congrArg (fun p : Fin n × Fin n => p.2.val) h
    omega
