import OMAStatements.S_mo_482400
import Mathlib

/-!
The projection has kernel W. On fixed vectors its inverse adds the conjugate, and this equivalence descends to the integer quotients.
-/

open OMA.S_mo_482400 in
theorem OMA.solution : type_of% @OMA.S_mo_482400.main := by
  intro V _ _ _ _ c hc W W' hww hsw hsw' p hp hp' R
  have ker (v : V) (hv : p v = 0) : v ∈ W := by
    have hm : v ∈ W ⊔ W' := by rw [hww.sup_eq_top]; trivial
    obtain ⟨x, hx, y, hy, rfl⟩ := Submodule.mem_sup.mp hm
    rw [map_add, hp x hx, zero_add] at hv
    have hy0 : (⟨y, hy⟩ : W') = 0 := (hp' ⟨y, hy⟩).symm.trans hv
    have hy' : y = 0 := congrArg Subtype.val hy0
    rwa [hy', add_zero]
  let f : R →ₗ[ℝ] W' := p.comp R.subtype
  let g : W' → R := fun w => ⟨w.val + c w.val, by
    change c (w.val + c w.val) = w.val + c w.val
    rw [map_add, hc, add_comm]⟩
  have fg (w : W') : f (g w) = w := by
    change p (w.val + c w.val) = w
    rw [map_add, hp', hp _ (hsw' _ w.property), add_zero]
  have gf (v : R) : g (f v) = v := by
    have h : (v - g (f v)).val ∈ W := by
      apply ker
      change f (v - g (f v)) = 0
      rw [map_sub, fg, sub_self]
    have h' := hsw _ h
    have he : c (v - g (f v)).val = (v - g (f v)).val := (v - g (f v)).property
    rw [he] at h'
    have hz : (v - g (f v)).val ∈ W ⊓ W' := ⟨h, h'⟩
    rw [hww.inf_eq_bot] at hz
    exact (sub_eq_zero.mp (show v - g (f v) = 0 from Subtype.ext hz)).symm
  let e : R ≃ₗ[ℝ] W' := { f with invFun := g, left_inv := gf, right_inv := fg }
  refine ⟨e, fun _ => rfl, fun _ => rfl, ?_, ?_⟩
  · intro Λ
    exact ⟨Submodule.Quotient.equiv Λ _ (e.restrictScalars ℤ) rfl⟩
  · intro v
    have hm : v - (g (p v)).val ∈ W := by
      apply ker
      rw [map_sub]
      exact sub_eq_zero.mpr (fg (p v)).symm
    refine ⟨(g (p v), ⟨_, hm⟩), (add_sub_cancel _ _).symm, ?_⟩
    rintro ⟨x, y⟩ h
    change v = x.val + y.val at h
    have hx : x = g (p v) := by
      rw [h, map_add, hp _ y.property, add_zero]
      exact (gf x).symm
    apply Prod.ext hx
    apply Subtype.ext
    change y.val = v - (g (p v)).val
    rw [← hx, h, add_sub_cancel_left]
