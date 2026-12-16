import OMAStatements.S_mo_264208
import Mathlib

/-!
The first coordinate forces the index to vanish. Linearization joins each field
to the same normalized constant field while preserving the column.
-/

open OMA.S_mo_264208 in
theorem OMA.solution : type_of% @OMA.S_mo_264208.main := by
  intro T G _ _ M
  have hz : ∀ k (g : G k), M.fibre k g = alpha → k = 0 := by
    intro k g h
    simpa [h, alpha] using M.commutator k g 0
  refine ⟨hz, ?_⟩
  let F := fun g : G 0 => fun x : T => M.normalize (M.velocity 0 g x)
  let c := fun _ : T => M.normalize (fun i => (alpha i : ℝ))
  have join : ∀ g : G 0, M.fibre 0 g = alpha → JoinedIn (fields M) c (F g) := by
    intro g hg
    obtain ⟨l, hl, hv⟩ := M.linearize g
    have e : c = F l := by
      funext x
      change M.normalize _ = M.normalize (M.velocity 0 l x)
      apply congrArg M.normalize
      funext i
      rw [hv, ← M.column, hg]
    rw [e]
    apply (hl.map M.transport).mono
    rintro _ ⟨a, ha, rfl⟩
    change M.H a = M.H g at ha
    refine ⟨0, a, ?_, rfl⟩
    funext i
    rw [M.column, ha, ← M.column, hg]
  have hi : M.fibre 0 M.identity = alpha := funext fun i =>
    (M.column _ i).trans (M.idColumn i)
  refine ⟨c, (join _ hi).source_mem, ?_⟩
  rintro _ ⟨k, g, hg, rfl⟩
  have hk := hz k g hg
  subst k
  exact join g hg
