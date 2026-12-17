import OMAStatements.S_mo_283629
import Mathlib

/-!
Write a local function as a section and use locality on the chart target.
Conversely choose a smooth chart whenever one exists. Linear functionals
separate vectors in the two derivative tests.
-/

open OMA.S_mo_283629 Filter Topology  in
open scoped ContDiff in
theorem OMA.solution : type_of% @OMA.S_mo_283629.main := by
  classical
  refine ⟨?_, ?_, ?_⟩
  · intro M E V W ι _ _ _ _ _ F H e a b L cover smooth loc
    constructor
    · rintro ⟨D, hd⟩ i j x hi hj f hf
      let s := writeIn (e j) (a j) f
      have hj' : readIn (e j) (a j) s =ᶠ[𝓝 (e j x)] f := by
        filter_upwards [(e j).open_target.mem_nhds ((e j).map_source hj)] with u hu
        simp [readIn, s, writeIn, (e j).right_inv hu]
      have hi' : readIn (e i) (a i) s = modelChange (e i) (e j) (a i) (a j) f := by
        funext u
        rfl
      have h1 := hd s i x hi (hi'.symm ▸ smooth i j x hi hj f hf)
      have h2 := hd s j x hj (hf.congr_of_eventuallyEq hj')
      rw [hi'] at h1
      rw [loc _ _ _ hj'] at h2
      rw [← h1, ← h2, Equiv.symm_apply_apply]
    · intro hc
      let good := fun (s : ∀ x, F x) x i => x ∈ (e i).source ∧
        ContDiffAt ℝ ∞ (readIn (e i) (a i) s) (e i x)
      have sel (s : ∀ x, F x) (x : M) : ∃ j, (∃ i, good s x i) → good s x j := by
        by_cases h : ∃ i, good s x i
        · exact ⟨h.choose, fun _ => h.choose_spec⟩
        · exact ⟨(cover x).choose, fun he => (h he).elim⟩
      choose k hk using sel
      refine ⟨fun s x => (b (k s x) x).symm
        (L (readIn (e (k s x)) (a (k s x)) s) (e (k s x) x)), ?_⟩
      intro s i x hi hf
      let j := k s x
      obtain ⟨hj, hg⟩ := hk s x ⟨i, hi, hf⟩
      change b i x ((b j x).symm (L (readIn (e j) (a j) s) (e j x))) = _
      rw [← hc i j x hi hj _ hg]
      apply loc
      filter_upwards [(e i).symm.continuousAt ((e i).map_source hi) |>.preimage_mem_nhds
        ((e j).open_source.mem_nhds (by rw [(e i).left_inv hi]; exact hj))] with u hu
      change (e i).symm u ∈ (e j).source at hu
      unfold modelChange readIn
      apply congrArg (a i ((e i).symm u))
      apply (a j ((e i).symm u)).injective
      rw [Equiv.apply_symm_apply]
      exact congrArg (fun y => a j y (s y)) ((e j).left_inv hu)
  · intro E _ _ φ x v w hφ
    constructor
    · intro h
      apply (SeparatingDual.eq_iff_forall_dual_eq (R := ℝ)).mpr
      intro g
      simpa only [fderiv_comp x g.differentiableAt hφ, g.fderiv,
        ContinuousLinearMap.comp_apply] using h g g.contDiff.contDiffAt
    · intro h f hf
      rw [fderiv_comp x (hf.differentiableAt (by simp)) hφ,
        ContinuousLinearMap.comp_apply, h]
  · intro E _ _ v h
    apply SeparatingDual.eq_zero_of_forall_dual_eq_zero (R := ℝ)
    intro g
    have hg := h g g.contDiff.contDiffAt
    have he : (⇑g ∘ Neg.neg) = ⇑(-g) := by ext u; simp
    rw [he, g.fderiv, (-g).fderiv] at hg
    change -(g v) = g v at hg
    linarith
