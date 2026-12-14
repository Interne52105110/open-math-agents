import OMAStatements.S_mo_333186
import Mathlib

/-!
Normalize the representative so that the functional takes value one.
Translation by the chosen vector identifies this slice with the kernel.
-/

open Projectivization in
theorem OMA.solution : type_of% @OMA.S_mo_333186.main := by
  intro K E _ _ _ α e he
  let U := {p : Projectivization K E // α p.rep ≠ 0}
  let f : U → LinearMap.ker α := fun p =>
    ⟨(α p.val.rep)⁻¹ • p.val.rep - e, by
      rw [LinearMap.mem_ker, map_sub, map_smul, smul_eq_mul, inv_mul_cancel₀ p.property, he,
        sub_self]⟩
  have recover (p : U) : ∀ h : (f p).val + e ≠ 0, mk K ((f p).val + e) h = p.val := by
    intro h
    apply Eq.trans _ (mk_rep p.val)
    apply (mk_eq_mk_iff' K _ _ _ _).mpr
    exact ⟨(α p.val.rep)⁻¹, (sub_add_cancel _ e).symm⟩
  have normOne (x : LinearMap.ker α) : α (x.val + e) = 1 := by
    rw [map_add, LinearMap.mem_ker.mp x.property, zero_add, he]
  have nz (x : LinearMap.ker α) : x.val + e ≠ 0 := by
    intro h
    have eq := normOne x
    rw [h, map_zero] at eq
    exact zero_ne_one eq
  refine ⟨(Equiv.ofBijective f ⟨?_, ?_⟩).symm⟩
  · intro p q hpq
    apply Subtype.ext
    have h := recover p (nz (f p))
    rw [hpq] at h
    exact h.symm.trans (recover q (nz (f q)))
  · intro x
    obtain ⟨a, ha⟩ := exists_smul_eq_mk_rep K _ (nz x)
    change (a : K) • (x.val + e) = _ at ha
    have hα : α (mk K _ (nz x)).rep = (a : K) := by
      rw [← ha, map_smul, normOne, smul_eq_mul, mul_one]
    refine ⟨⟨mk K _ (nz x), hα.symm ▸ a.ne_zero⟩, ?_⟩
    apply Subtype.ext
    change (α (mk K _ (nz x)).rep)⁻¹ • (mk K _ (nz x)).rep - e = x.val
    rw [hα, ← ha, inv_smul_smul₀ a.ne_zero, add_sub_cancel_right]
