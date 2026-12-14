import OMAStatements.S_mo_435827
import Mathlib

/-!
Iterate divisibility and move the resulting scalar across each pure tensor. Apply the localization universal property to the integral linear maps.
-/

open TensorProduct in
theorem OMA.solution : type_of% @OMA.S_mo_435827.main := by
  constructor
  · intro l A _ hd n z
    have divi (m : ℕ) (x : A) : ∃ y : A, (l ^ m) • y = x := by
      induction m generalizing x with
      | zero => exact ⟨x, by simp⟩
      | succ m ih =>
        obtain ⟨a, rfl⟩ := ih x
        obtain ⟨b, rfl⟩ := hd a
        exact ⟨b, by rw [pow_succ, mul_smul]⟩
    induction z using TensorProduct.induction_on with
    | zero => rfl
    | add a b ha hb => rw [ha, hb, add_zero]
    | tmul a b =>
      obtain ⟨x, rfl⟩ := divi n a
      rw [TensorProduct.smul_tmul, nsmul_eq_mul, ZMod.natCast_self, zero_mul,
        TensorProduct.tmul_zero]
  · intro l M _
    let S := Submonoid.powers (l : ℤ)
    constructor
    · intro x n hx
      rw [← LocalizedModule.zero_mk (1 : S), LocalizedModule.mk_eq]
      refine ⟨⟨(l : ℤ) ^ n, n, rfl⟩, ?_⟩
      rw [one_smul, smul_zero, smul_zero]
      change (l : ℤ) ^ n • x = 0
      rwa [← Nat.cast_pow, natCast_zsmul]
    · intro N _ f hf
      have u : IsUnit (algebraMap ℤ (Module.End ℤ N) (l : ℤ)) :=
        (Module.End.isUnit_iff _).mpr hf
      have units (s : S) : IsUnit (algebraMap ℤ (Module.End ℤ N) s.val) := by
        obtain ⟨n, hn⟩ := s.property
        rw [← hn, map_pow]
        exact u.pow n
      refine ⟨(LocalizedModule.lift S f.toIntLinearMap units).toAddMonoidHom, ?_, ?_⟩
      · intro x
        exact LinearMap.congr_fun (LocalizedModule.lift_comp S f.toIntLinearMap units) x
      · intro g hg
        let _ : Module ℤ (LocalizedModule S M) := OreLocalization.instModuleOfIsScalarTower
        have eq := LocalizedModule.lift_unique S f.toIntLinearMap units
          { toFun := g
            map_add' := g.map_add
            map_smul' := by
              intro c x
              simpa only [Int.cast_id, RingHom.id_apply] using
                (map_intCast_smul g ℤ ℤ c x) }
          (by apply LinearMap.ext; exact hg)
        exact congrArg LinearMap.toAddMonoidHom eq.symm