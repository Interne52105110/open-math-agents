import OMAStatements.S_mo_212092
import Mathlib

/-!
`free` is open: at a free point `y` pick a basis `b`, and a chart `i` with `g i y = b`. The
residue cokernel at `y` vanishes, so `ρ i y` lies outside the (closed) support of `N i`. At any
point `y'` of the chart whose image lies outside the support, the residue cokernel of `g i y'`
vanishes, so `g i y'` is surjective by Nakayama, and bijective by the Orzech property (there is an
injective pair into `F y'`). `good` is the complement of the image of the closed set `freeᶜ`
under the proper (hence closed) map `p`. `V` is the image of `good` under the flat, locally
finitely presented (hence open) map `q`.
-/

open CategoryTheory AlgebraicGeometry in
open scoped TensorProduct in
theorem OMA.solution : type_of% @OMA.S_mo_212092.main := by
  intro _ _ _ p q _ _ _ _ R F _ _ _ _ _ _ _ U A N _ _ _ _ ρ g hinj hρ hcover hres free good
  have hfree : IsOpen free := by
    rw [isOpen_iff_forall_mem_open]
    intro y hy
    obtain ⟨e⟩ := hy
    obtain ⟨i, hyi, hgi⟩ := hcover y e.toLinearMap
    have hS : IsOpen (Module.support (A i) (N i))ᶜ := Module.isClosed_support.isOpen_compl
    refine ⟨Subtype.val '' (ρ i ⁻¹' (Module.support (A i) (N i))ᶜ), ?_,
      (U i).isOpen.isOpenMap_subtype_val _ ((hρ i).isOpen_preimage _ hS), ⟨⟨y, hyi⟩, ?_, rfl⟩⟩
    · rintro _ ⟨y', hy', rfl⟩
      obtain ⟨E⟩ := hres i y'
      have h1 : Subsingleton ((ρ i y').asIdeal.ResidueField ⊗[A i] N i) := by
        rw [← not_nontrivial_iff_subsingleton,
          ← Module.mem_support_iff_nontrivial_residueField_tensorProduct]
        exact hy'
      have h2 : Subsingleton (IsLocalRing.ResidueField (R y'.val) ⊗[R y'.val]
          (F y'.val ⧸ LinearMap.range (g i y'))) := @Equiv.subsingleton _ _ E.symm h1
      rw [IsLocalRing.subsingleton_tensorProduct, Submodule.Quotient.subsingleton_iff,
        LinearMap.range_eq_top] at h2
      obtain ⟨b', hb'⟩ := hinj y'.val
      exact ⟨LinearEquiv.ofBijective (g i y')
        (OrzechProperty.bijective_of_surjective_of_injective b' (g i y') hb' h2)⟩
    · obtain ⟨E⟩ := hres i ⟨y, hyi⟩
      have h2 : Subsingleton (IsLocalRing.ResidueField (R y) ⊗[R y]
          (F y ⧸ LinearMap.range (g i ⟨y, hyi⟩))) := by
        rw [IsLocalRing.subsingleton_tensorProduct, Submodule.Quotient.subsingleton_iff,
          LinearMap.range_eq_top, hgi]
        exact e.surjective
      show ρ i ⟨y, hyi⟩ ∉ Module.support (A i) (N i)
      rw [Module.mem_support_iff_nontrivial_residueField_tensorProduct,
        not_nontrivial_iff_subsingleton]
      exact @Equiv.subsingleton _ _ E h2
  have hgood_eq : good = (p '' freeᶜ)ᶜ := by
    ext t
    exact ⟨fun h ⟨y, hy, hpy⟩ => hy (h y hpy),
      fun h y hpy => by_contra fun hy => h ⟨y, hy, hpy⟩⟩
  have hgood : IsOpen good := by
    rw [hgood_eq]
    exact (p.isClosedMap _ hfree.isClosed_compl).isOpen_compl
  refine ⟨hfree, hgood, ⟨q '' good, q.isOpenMap _ hgood⟩, fun m => ?_⟩
  exact ⟨fun ⟨t, ht, h⟩ => ⟨t, h, ht⟩, fun ⟨t, h, ht⟩ => ⟨t, ht, h⟩⟩
