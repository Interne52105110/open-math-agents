import OMAStatements.S_mo_379487
import Mathlib

/-! A central element `z` acts on the tensor product by the scalar `χV z * χW z` and on `U` by
`χU z`. An intertwiner therefore satisfies `(χU z - χV z * χW z) • f u = 0`, and the scalar is
nonzero for the given `z`. -/

theorem OMA.solution : type_of% @OMA.S_mo_379487.main := by
  rintro K G V W U _ _ _ _ _ _ _ _ ρV ρW ρU χV χW χU hV hW hU ⟨z, hz⟩ f hf
  have h1 : ρV z.val = (χV z : K) • LinearMap.id := LinearMap.ext fun v => hV z v
  have h2 : ρW z.val = (χW z : K) • LinearMap.id := LinearMap.ext fun w => hW z w
  have h3 : (ρV.tprod ρW) z.val = ((χV z : K) * (χW z : K)) • LinearMap.id := by
    rw [Representation.tprod_apply, h1, h2, TensorProduct.map_smul_left,
      TensorProduct.map_smul_right, TensorProduct.map_id, smul_smul]
  ext u
  have h4 := hf z.val u
  rw [hU, map_smul, h3] at h4
  simp only [LinearMap.smul_apply, LinearMap.id_coe, id_eq] at h4
  have h5 : ((χU z : K) - (χV z : K) * (χW z : K)) • f u = 0 := by
    rw [sub_smul, h4, sub_self]
  rcases smul_eq_zero.mp h5 with h | h
  · exact absurd (Units.ext (by rw [Units.val_mul]; exact sub_eq_zero.mp h)) hz
  · simpa using h
