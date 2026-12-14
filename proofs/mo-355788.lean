import OMAStatements.S_mo_355788
import Mathlib

/-!
Conjugation acts on the abelianization. Kernel elements act by inner automorphisms, which become trivial there. Descend across the quotient by the kernel.
-/

theorem OMA.solution : type_of% @OMA.S_mo_355788.main := by
  intro F π _ _ φ hφ
  let c : F →* MulAut (Abelianization φ.ker) :=
    { toFun := fun x => (MulAut.conjNormal (H := φ.ker) x).abelianizationCongr
      map_one' := by
        apply MulEquiv.ext
        intro z
        refine QuotientGroup.induction_on z fun k => ?_
        rw [map_one]
        rfl
      map_mul' := by
        intro x y
        apply MulEquiv.ext
        intro z
        refine QuotientGroup.induction_on z fun k => ?_
        rw [map_mul]
        rfl }
  have hk : φ.ker ≤ c.ker := by
    intro x hx
    let a : φ.ker := ⟨x, hx⟩
    apply MulEquiv.ext
    intro z
    refine QuotientGroup.induction_on z fun k => ?_
    change Abelianization.of (a * k * a⁻¹) = Abelianization.of k
    rw [map_mul, map_mul, map_inv, mul_comm (Abelianization.of a), mul_assoc,
      mul_inv_cancel, mul_one]
  let e := QuotientGroup.quotientKerEquivOfSurjective φ hφ
  let ρ := (QuotientGroup.lift φ.ker c hk).comp e.symm.toMonoidHom
  have hr (x : F) : ρ (φ x) = c x := by
    change QuotientGroup.lift φ.ker c hk (e.symm (e (x : F ⧸ φ.ker))) = c x
    rw [e.symm_apply_apply]
    rfl
  refine ⟨ρ, ?_, ?_⟩
  · intro x k
    rw [hr]
    rfl
  · intro σ hσ
    apply MonoidHom.ext
    intro y
    obtain ⟨x, rfl⟩ := hφ y
    rw [hr]
    apply MulEquiv.ext
    intro z
    exact QuotientGroup.induction_on z (hσ x)
