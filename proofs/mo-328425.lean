import OMAStatements.S_mo_328425
import Mathlib

/-!
Injectivity: if `f a` and `f b` have the same class modulo `L`, then `a⁻¹ * b` lies in
`L.comap f = K`, so `a` and `b` have the same class modulo `K`. Surjectivity: the induced
map sends the class of `g` to the class of `f g`, and these reach every class by hypothesis.
-/

theorem OMA.solution : type_of% @OMA.S_mo_328425.main := by
  intro G H _ _ K _ L _ f h hs
  refine ⟨?_, ?_⟩
  · intro a b hab
    obtain ⟨a, rfl⟩ := QuotientGroup.mk_surjective a
    obtain ⟨b, rfl⟩ := QuotientGroup.mk_surjective b
    rw [QuotientGroup.map_mk, QuotientGroup.map_mk, QuotientGroup.eq] at hab
    rw [QuotientGroup.eq]
    apply h.ge
    show f (a⁻¹ * b) ∈ L
    rw [map_mul, map_inv]
    exact hab
  · intro y
    obtain ⟨g, hg⟩ := hs y
    exact ⟨g, hg⟩
