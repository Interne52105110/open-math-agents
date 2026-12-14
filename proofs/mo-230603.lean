import OMAStatements.S_mo_230603
import Mathlib

/-!
Pull sections back by a local inverse. Every section agrees locally with a pullback, which determines the lifted operator and gives equivariance.
-/

open OMA.S_mo_230603 Filter Topology in
theorem OMA.solution : type_of% @OMA.S_mo_230603.main := by
  intro M T E F G _ _ _ _ _ _ p hp hg D hd
  let L (u : T → E) (x : T) := D (u ∘ hp.localInverseAt x) (p x)
  have hl : IsLocalOp L := by
    intro u v x h
    apply hd
    have hc := (hp.localInverseAt x).continuousAt
      (show p x ∈ (hp.localInverseAt x).source by simp)
    have ht : Tendsto (hp.localInverseAt x) (𝓝 (p x)) (𝓝 x) := by
      simpa only [ContinuousAt, hp.localInverseAt_apply_self] using hc
    exact h.comp_tendsto ht
  have pull (s : M → E) : L (s ∘ p) = D s ∘ p := by
    funext x
    apply hd
    filter_upwards [(hp.localInverseAt x).open_source.mem_nhds
      (show p x ∈ (hp.localInverseAt x).source by simp)] with y hy
    exact congrArg s (hp.apply_localInverseAt_of_mem hy)
  have rep (u : T → E) (x : T) : ∃ s : M → E, u =ᶠ[𝓝 x] s ∘ p := by
    obtain ⟨e, he, ep⟩ := hp x
    refine ⟨u ∘ e.symm, ?_⟩
    filter_upwards [e.open_source.mem_nhds he] with y hy
    change u y = u (e.symm (p y))
    rw [ep, e.left_inv hy]
  refine ⟨L, ⟨hl, pull, ?_⟩, ?_⟩
  · intro g u x
    obtain ⟨s, hs⟩ := rep u (g • x)
    have h : (fun y => u (g • y)) =ᶠ[𝓝 x] s ∘ p := by
      filter_upwards [(continuous_const_smul g).continuousAt.eventually hs] with y hy
      simpa only [Function.comp_apply, hg] using hy
    rw [hl _ _ x h, hl _ _ _ hs, pull, Function.comp_apply, Function.comp_apply, hg]
  rintro B ⟨hb, hb', _⟩
  funext u x
  obtain ⟨s, hs⟩ := rep u x
  rw [hb _ _ _ hs, hl _ _ _ hs, hb', pull]
