import OMAStatements.S_mo_226380
import Mathlib

/-!
The augmentation kills boundaries. Paths from one base point realize every cycle of total weight zero. Differences of representatives give the final action.
-/

open OMA.S_mo_226380 in
theorem OMA.solution : type_of% @OMA.S_mo_226380.main := by
  classical
  intro X _ _ p ι _ dim point
  have hb (γ : C(unitInterval, X)) :
      boundary X p (Finsupp.single γ 1) =
        Finsupp.single (γ 1) 1 - Finsupp.single (γ 0) 1 := by
    simp [boundary]
  refine ⟨Submodule.span_le.mpr ?_, ⟨?_, ?_⟩, ?_⟩
  · rintro _ ⟨s,rfl⟩
    change boundary X p (faces X p s) = 0
    rw [faces, map_add, map_sub, hb, hb, hb]
    have h1 : (s.comp edge12) 1 = (s.comp edge02) 1 := rfl
    have h2 : (s.comp edge12) 0 = (s.comp edge01) 1 := rfl
    have h3 : (s.comp edge02) 0 = (s.comp edge01) 0 := rfl
    rw [h1,h2,h3]
    abel
  · rintro ⟨_,γ,-,hγ⟩
    let aug := Finsupp.linearCombination (ZMod p) (fun _ : X => (1 : ZMod p))
    have hz : aug (boundary X p γ) = 0 := by
      clear hγ
      induction γ using Finsupp.induction_linear with
      | zero => simp
      | add f g hf hg => rw [map_add, map_add, hf, hg, add_zero]
      | single a b => simp [boundary, aug]
    rw [hγ] at hz
    simpa [eulerCycle, aug] using hz
  · intro h
    obtain ⟨x⟩ := (inferInstance : Nonempty X)
    let γ (i : ι) := (PathConnectedSpace.somePath x (point i)).toContinuousMap
    let z := ∑ i, (-1 : ZMod p) ^ dim i • Finsupp.single (γ i) (1 : ZMod p)
    refine ⟨_,z,rfl,?_⟩
    simp only [z, map_sum, map_smul, hb, smul_sub, Finset.sum_sub_distrib]
    have h0 (i : ι) : γ i 0 = x := (PathConnectedSpace.somePath x (point i)).source
    have h1 (i : ι) : γ i 1 = point i := (PathConnectedSpace.somePath x (point i)).target
    simp only [h0, h1, ← Finset.sum_smul, h, zero_smul, sub_zero, eulerCycle]
  · rintro c ⟨u,rfl,hu⟩ d
    constructor
    · rintro ⟨v,rfl,hv⟩
      refine ⟨_, ⟨⟨v-u,rfl,by rw [map_sub,hv,hu,sub_self]⟩, by rw [map_sub,sub_add_cancel]⟩, ?_⟩
      intro y hy
      rw [map_sub]
      exact eq_sub_iff_add_eq.mpr hy.2
    · rintro ⟨_,⟨⟨v,rfl,hv⟩,rfl⟩,_⟩
      exact ⟨v+u,map_add _ _ _,by rw [map_add,hv,hu,zero_add]⟩
