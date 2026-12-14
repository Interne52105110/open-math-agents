import OMAStatements.S_mo_415554
import Mathlib

/-!
Use a single identity chart for an arbitrary subset. On an open overlap,
the chain rule gives a left inverse to the transition derivative.
The union of charts of a fixed dimension is then clopen.
-/

open OMA.S_mo_415554 Topology in
theorem OMA.solution : type_of% @OMA.S_mo_415554.main := by
  constructor
  · intro n S
    let e : (Set.univ : Set S) ≃ₜ S :=
      { toFun := fun x => x.val
        invFun := fun x => ⟨x, trivial⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl
        continuous_toFun := continuous_subtype_val
        continuous_invFun := continuous_id.subtype_mk _ }
    let c : MultufoldChart S := ⟨n, Set.univ, isOpen_univ, S, e⟩
    refine ⟨⟨Unit, fun _ => c, fun _ => ⟨(), trivial⟩, ?_⟩⟩
    exact fun _ _ => ⟨Set.univ, Set.univ, id, isOpen_univ, isOpen_univ,
      contDiff_id.contDiffOn, fun _ _ _ => ⟨trivial, rfl, trivial⟩⟩
  intro X _ A
  have dimle (i j : A.ι) (x : X) (hi : x ∈ (A.chart i).source)
      (hj : x ∈ (A.chart j).source) : (A.chart i).dim ≤ (A.chart j).dim := by
    obtain ⟨F, hF⟩ := A.diff_transition i j
    obtain ⟨G, hG⟩ := A.diff_transition j i
    obtain ⟨df, hf⟩ := hF x hi hj
    obtain ⟨dg, hg⟩ := hG x hj hi
    let z := ((A.chart i).toHomeomorph ⟨x, hi⟩).val
    have d : DifferentiableAt ℝ G (F z) := by
      unfold z
      rw [hf x hi hj]
      exact dg
    have he : G ∘ F =ᶠ[𝓝 z] id := by
      let U := (Subtype.val : (A.chart i).source → X) ⁻¹' (A.chart j).source
      have hu : IsOpen U := (A.chart j).isOpen_source.preimage continuous_subtype_val
      have ho := (A.isOpen_target i).isOpenMap_subtype_val _
        ((A.chart i).toHomeomorph.isOpenMap U hu)
      apply Filter.eventually_of_mem (ho.mem_nhds ⟨_, ⟨⟨x, hi⟩, hj, rfl⟩, rfl⟩)
      rintro _ ⟨_, ⟨⟨y, hy⟩, hyj, rfl⟩, rfl⟩
      rw [Function.comp_apply, hf y hy hyj, hg y hyj hy]
      rfl
    have eq : fderiv ℝ (G ∘ F) z = fderiv ℝ id z := he.fderiv_eq
    rw [fderiv_comp z d df, fderiv_id] at eq
    have left : Function.LeftInverse (fderiv ℝ G (F z)) (fderiv ℝ F z) :=
      fun v => DFunLike.congr_fun eq v
    have h := LinearMap.finrank_le_finrank_of_injective
      (f := (fderiv ℝ F z).toLinearMap) left.injective
    simpa using h
  have same (i j : A.ι) (x : X) (hi : x ∈ (A.chart i).source)
      (hj : x ∈ (A.chart j).source) : (A.chart i).dim = (A.chart j).dim :=
    le_antisymm (dimle i j x hi hj) (dimle j i x hj hi)
  refine ⟨same, ?_⟩
  rintro _ i j ⟨x, hx⟩ ⟨y, hy⟩
  let U := {z : X | ∃ k, z ∈ (A.chart k).source ∧ (A.chart i).dim = (A.chart k).dim}
  have cl : IsClopen U := by
    constructor
    · apply isOpen_compl_iff.mp
      apply isOpen_iff_forall_mem_open.mpr
      intro z hz
      obtain ⟨k, hk⟩ := A.covers z
      refine ⟨_, ?_, (A.chart k).isOpen_source, hk⟩
      rintro w hw ⟨l, hl, h⟩
      exact hz ⟨k, hk, h.trans (same l k w hl hw)⟩
    · apply isOpen_iff_forall_mem_open.mpr
      rintro z ⟨k, hk, h⟩
      exact ⟨_, fun _ hw => ⟨k, hw, h⟩, (A.chart k).isOpen_source, hk⟩
  have h : y ∈ U := cl.eq_univ ⟨x, i, hx, rfl⟩ ▸ Set.mem_univ y
  obtain ⟨k, hk, he⟩ := h
  exact he.trans (same k j y hk hy)
