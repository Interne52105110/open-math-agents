import OMAStatements.S_mo_87082
import Mathlib

/-!
Lift the sequence to the given family and take a converging subsequence.
Postcomposition is continuous for the compact-open topology.
-/

open OMA.S_mo_87082 Filter in
open scoped Topology in
theorem OMA.solution : type_of% @OMA.S_mo_87082.main := by
  intro U X _ _ _ _ π _ hπ F hF
  constructor
  · rintro _ ⟨f, hf, rfl⟩
    exact hπ.comp (hF.1 f hf)
  intro u hu
  change ∀ n, ∃ v ∈ F, π ∘ v = u n at hu
  choose v hv he using hu
  obtain ⟨s, f, hs, hf, ht⟩ := hF.2 v hv
  refine ⟨s, π ∘ f, hs, hπ.comp hf, ?_⟩
  let V : ℕ → C(U, unitDisk) := fun n => ⟨v (s n), (hF.1 _ (hv (s n))).continuous⟩
  let g : C(U, unitDisk) := ⟨f, hf.continuous⟩
  let p : C(unitDisk, X) := ⟨π, hπ.continuous⟩
  have hvlim : Tendsto V atTop (𝓝 g) :=
    ContinuousMap.tendsto_iff_forall_isCompact_tendstoUniformlyOn.mpr ht
  have hlim := ((ContinuousMap.continuous_postcomp p).tendsto g).comp hvlim
  have eu : u = fun n => π ∘ v n := funext fun n => (he n).symm
  rw [eu]
  exact ContinuousMap.tendsto_iff_forall_isCompact_tendstoUniformlyOn.mp hlim
