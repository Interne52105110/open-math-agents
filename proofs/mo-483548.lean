import OMAStatements.S_mo_483548
import Mathlib

/-!
The companion centralizes the torus, but has no nonzero eigenvector over F₂.
A shear rules out the full group.
-/

open OMA.S_mo_483548 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_483548.main) := by
  have hc : companion (ZMod 2) ∈ centralizerPoints (ZMod 2) := by
    refine ⟨?_, ?_⟩
    · simp [companion, Matrix.det_fin_two]
    · intro B _ f Y hY
      have hm : (companion (ZMod 2)).map f = companion B := by
        ext i j
        fin_cases i <;> fin_cases j <;> simp [companion]
      rw [hm]
      exact hY.2.symm
  rintro (h | ⟨P, hp, h⟩)
  · let X : Mat₂ (ZMod 2) := !![1, 1; 0, 1]
    have hx := (h _ (RingHom.id _) X).mpr (by simp [X, Matrix.det_fin_two])
    have he := hx.2 _ (RingHom.id _) (companion (ZMod 2)) ⟨hc.1, rfl⟩
    exact (by decide : (X.map (RingHom.id _) * companion (ZMod 2)) 0 0 ≠
      (companion (ZMod 2) * X.map (RingHom.id _)) 0 0) (congrArg (fun M => M 0 0) he)
  · obtain ⟨a,b,he⟩ := ((h _ (RingHom.id _) _).mp hc).2
    have hz : ∀ a x y : ZMod 2, y = x * a → x + y = y * a → x = 0 ∧ y = 0 := by
      decide
    have e := congrArg (fun M => M 0 0) he
    have f := congrArg (fun M => M 1 0) he
    simp [Matrix.mul_apply, Fin.sum_univ_two, companion] at e f
    obtain ⟨u,v⟩ := hz a (P 0 0) (P 1 0) e f
    simp [Matrix.det_fin_two, u, v] at hp
