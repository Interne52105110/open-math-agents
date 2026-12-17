import OMAStatements.S_mo_177214
import Mathlib

/-!
Evaluation into Bool forces connected components to be singletons.
Single-coordinate flips converge to the constant map, ruling out isolation.
-/

open OMA.S_mo_177214 Filter Topology in
theorem OMA.solution : type_of% @OMA.S_mo_177214.main := by
  intro U hu h E _ _ chart hc
  have := hc.locallyConnectedSpace
  let a : U := ⟨_, h⟩
  have ho : IsOpen ({a} : Set U) := by
    have e : connectedComponent a = {a} := by
      apply Set.eq_singleton_iff_unique_mem.mpr
      refine ⟨mem_connectedComponent, ?_⟩
      intro b hb
      apply Subtype.ext
      ext z
      have ev : Continuous (fun u : U => u.val z) :=
        (continuous_eval_const z).comp continuous_subtype_val
      exact (isPreconnected_connectedComponent.image _ ev.continuousOn).subsingleton
        ⟨b, hb, rfl⟩ ⟨a, mem_connectedComponent, rfl⟩
    rw [← e]
    exact isOpen_connectedComponent
  have hs := hu.isOpenEmbedding_subtypeVal.isOpenMap _ ho
  rw [Set.image_singleton] at hs
  let F : (ℕ → Bool) → C(ℕ × ℝ, Bool) := fun b =>
    ⟨fun z => b z.1, (continuous_of_discreteTopology (f := b)).comp continuous_fst⟩
  have cf : Continuous F := by
    apply ContinuousMap.continuous_of_continuous_uncurry
    change Continuous (fun z : (ℕ → Bool) × (ℕ × ℝ) => z.1 z.2.1)
    rw [continuous_iff_continuousAt]
    intro z
    have e : ∀ᶠ w : (ℕ → Bool) × (ℕ × ℝ) in 𝓝 z, w.2.1 = z.2.1 :=
      (show Continuous (fun w : (ℕ → Bool) × (ℕ × ℝ) => w.2.1) from
        continuous_snd.fst).continuousAt.preimage_mem_nhds
          ((isOpen_discrete {z.2.1}).mem_nhds rfl)
    have ev : Continuous (fun w : (ℕ → Bool) × (ℕ × ℝ) => w.1 z.2.1) :=
      (continuous_apply _).comp continuous_fst
    apply ev.continuousAt.congr
    filter_upwards [e] with w hw
    rw [hw]
  let b := fun n i : ℕ => decide (n = i)
  have ht : Tendsto b atTop (𝓝 (fun _ => false)) := by
    apply tendsto_pi_nhds.mpr
    intro i
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_gt_atTop i] with n hn
    simp [b, hn.ne']
  obtain ⟨n, hn⟩ := ((cf.continuousAt.tendsto.comp ht).eventually
    (hs.eventually_mem (show F (fun _ => false) ∈ {a.val} from rfl))).exists
  have he : F (b n) = a.val := hn
  have bad := DFunLike.congr_fun he (n, 0)
  simp [F, b, a] at bad
