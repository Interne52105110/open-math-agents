import OMAStatements.S_mo_46415
import Mathlib

/-!
Descend through the epi to obtain the lift. Conversely pull back the quotient
along the lift, and use full faithfulness to reflect its defining equation.
-/

open OMA.S_mo_46415 CategoryTheory CategoryTheory.Limits in
theorem OMA.solution : type_of% @OMA.S_mo_46415.main := by
  intro C _ _ A M B D a π j _ _ _ z
  have e : Realises a π j ↔ ∃ s : D ⟶ cokernel a, s ≫ cokernel.desc a π z = j := by
    constructor
    · rintro ⟨N,n,q,_,hq,h,_,v,hv⟩
      have w : kernel.ι q ≫ n ≫ cokernel.π a = 0 := by
        rw [← Category.assoc, ← hv, Category.assoc, cokernel.condition, comp_zero]
      refine ⟨Abelian.epiDesc q _ w, ?_⟩
      rw [← cancel_epi q, ← Category.assoc, Abelian.comp_epiDesc, Category.assoc,
        cokernel.π_desc, h]
    · rintro ⟨s,hs⟩
      have : Mono s := by
        have h : Mono (s ≫ cokernel.desc a π z) := hs.symm ▸ (inferInstance : Mono j)
        exact mono_of_mono s (cokernel.desc a π z)
      refine ⟨pullback (cokernel.π a) s, pullback.fst _ _, pullback.snd _ _,
        inferInstance, inferInstance, ?_, ?_, ?_⟩
      · rw [← hs, ← Category.assoc, ← pullback.condition, Category.assoc, cokernel.π_desc]
      · exact ⟨pullback.lift a 0 (by rw [cokernel.condition, zero_comp]), pullback.lift_fst ..⟩
      · have w : (kernel.ι (pullback.snd (cokernel.π a) s) ≫ pullback.fst _ _) ≫
            cokernel.π a = 0 := by
          rw [Category.assoc, pullback.condition, ← Category.assoc, kernel.condition, zero_comp]
        exact ⟨Abelian.monoLift a _ w, Abelian.monoLift_comp a _ w⟩
  refine ⟨e, ?_⟩
  intro H _ F _ _
  rw [e]
  constructor
  · rintro ⟨s,h⟩
    exact ⟨F.map s, by rw [← F.map_comp,h]⟩
  · rintro ⟨s,h⟩
    exact ⟨F.preimage s, F.map_injective (by rw [F.map_comp,F.map_preimage,h])⟩
