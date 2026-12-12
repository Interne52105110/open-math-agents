import OMAStatements.S_mo_104538
import Mathlib

/-!
Rescale the decomposition by the reciprocal coefficient. For a larger denominator,
add the remaining nef multiple before rescaling. Pullback preserves the equality.
-/

theorem OMA.solution : type_of% @OMA.S_mo_104538.main := by
  intro V W _ _ _ _ NV AV EV NW AW EW hn ha hadd _ _ f fn fa fe
  refine ⟨?_, ?_, ?_⟩
  · intro D _
    constructor
    · rintro ⟨k,A,E,hk,hA,hE,he⟩
      refine ⟨k⁻¹,E,inv_pos.mpr hk,hE,?_⟩
      rw [eq_sub_iff_add_eq.mpr he.symm] at hA
      have h := ha _ _ (inv_pos.mpr hk) hA
      rwa [smul_sub, inv_smul_smul₀ hk.ne'] at h
    · rintro ⟨e,E,he,hE,hA⟩
      refine ⟨e⁻¹, e⁻¹ • (D - e • E), E, inv_pos.mpr he, ha _ _ (inv_pos.mpr he) hA, hE, ?_⟩
      rw [smul_sub, inv_smul_smul₀ he.ne', sub_add_cancel]
  · intro D A E k h hD hA hk kh he
    have hh := hk.trans kh
    have H := ha _ _ (inv_pos.mpr hh) (hadd _ _ (hn _ _ (sub_nonneg.mpr kh.le) hD) hA)
    rw [sub_smul, he, show h • D - (A + E) + A = h • D - E by abel, smul_sub, inv_smul_smul₀ hh.ne'] at H
    rwa [one_div]
  · rintro D hD ⟨k,A,E,hk,hA,hE,he⟩
    refine ⟨fn D hD,k,f A,f E,hk,fa A hA,fe E hE,?_⟩
    rw [← map_smul, he, map_add]
