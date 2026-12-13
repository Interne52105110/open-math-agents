import OMAStatements.S_mo_424658
import Mathlib

/-!
Identify the kernel pointwise, then descend conjugation to the quotient. Automorphisms transport inner automorphisms to inner automorphisms.
-/

theorem OMA.solution : type_of% @OMA.S_mo_424658.main := by
  intro G _
  have hk : (MulAut.conj (G := G)).ker = Subgroup.center G := by
    ext x
    rw [MonoidHom.mem_ker, Subgroup.mem_center_iff]
    constructor
    · intro h y
      have hy : x * y * x⁻¹ = y := DFunLike.congr_fun h y
      exact (mul_inv_eq_iff_eq_mul.mp hy).symm
    · intro h
      ext y
      change x * y * x⁻¹ = y
      exact mul_inv_eq_iff_eq_mul.mpr (h y).symm
  refine ⟨hk, ?_, ?_⟩
  · suffices aux : ∀ (N : Subgroup G) [N.Normal], (MulAut.conj (G := G)).ker = N →
        ∃ Φ : (G ⧸ N) →* MulAut G, Function.Injective Φ ∧
          Φ.range = (MulAut.conj (G := G)).range from aux _ hk
    intro N _ hN
    subst N
    refine ⟨QuotientGroup.kerLift MulAut.conj, QuotientGroup.kerLift_injective _, ?_⟩
    ext φ
    constructor
    · rintro ⟨q, rfl⟩
      obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q
      exact ⟨g, rfl⟩
    · rintro ⟨g, rfl⟩
      exact ⟨QuotientGroup.mk g, rfl⟩
  · constructor
    rintro _ ⟨g, rfl⟩ φ
    refine ⟨φ g, ?_⟩
    ext y
    change φ g * y * (φ g)⁻¹ = φ (g * φ.symm y * g⁻¹)
    simp
