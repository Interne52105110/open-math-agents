import OMAStatements.S_mo_426113
import Mathlib

/-!
Every parameter is good: a compact first countable space is sequentially compact, so the sequence
has a convergent subsequence, and by continuity of the norm of the field its limit is a zero.
Hence the set of good parameters is the whole space, which is residual.
-/

theorem OMA.solution : type_of% @OMA.S_mo_426113.main := by
  intro M P _ _ _ _ E _ X hX good
  have h : good = Set.univ := by
    refine Set.eq_univ_of_forall fun p => ?_
    intro u hu
    obtain ⟨x, s, hs, hx⟩ := CompactSpace.tendsto_subseq u
    refine ⟨x, ?_, s, hs, hx⟩
    have h1 : Filter.Tendsto (fun n => ‖X p (u (s n))‖) Filter.atTop (nhds ‖X p x‖) :=
      ((hX p).tendsto x).comp hx
    have h2 : Filter.Tendsto (fun n => ‖X p (u (s n))‖) Filter.atTop (nhds 0) :=
      hu.comp hs.tendsto_atTop
    exact norm_eq_zero.mp (tendsto_nhds_unique h1 h2)
  refine ⟨h, ?_⟩
  rw [h]
  exact Filter.univ_mem
