import OMAStatements.S_mo_321785
import Mathlib

/-!
Limits are created on underlying types. Projection onto the first axis
is coequalized with zero by multiplying coordinates, but that function
cannot factor through the additive quotient.
-/

open CategoryTheory CategoryTheory.Limits in
theorem OMA.solution : type_of% @OMA.S_mo_321785.main := by
  constructor
  · intro R _
    exact ⟨inferInstance, fun _ _ _ => inferInstance⟩
  · let M := ModuleCat.of ℤ (ℤ × ℤ)
    let f : M ⟶ M := ModuleCat.ofHom
      ((LinearMap.fst ℤ ℤ ℤ).prod (0 : (ℤ × ℤ) →ₗ[ℤ] ℤ))
    refine ⟨M, f, ?_⟩
    intro hp
    let G := forget (ModuleCat.{0} ℤ)
    let k : G.obj M ⟶ (ℤ : Type) := TypeCat.ofHom (fun x : ℤ × ℤ => x.1 * x.2)
    have hk : G.map f ≫ k = G.map (0 : M ⟶ M) ≫ k := by
      ext x
      change (x : ℤ × ℤ).1 * 0 = (0 : ℤ) * 0
      simp
    obtain ⟨l, hl⟩ := Cofork.IsColimit.desc'
      (isColimitOfHasCoequalizerOfPreservesColimit G f 0) k hk
    let q := coequalizer.π f 0
    have hq : q.hom (1, 0) = 0 := by
      have hh := ConcreteCategory.congr_hom (coequalizer.condition f 0) ((1, 0) : ℤ × ℤ)
      change q.hom (1, 0) = q.hom 0 at hh
      exact hh.trans (map_zero _)
    have he : q.hom (1, 1) = q.hom (0, 1) := by
      rw [show ((1, 1) : ℤ × ℤ) = (1, 0) + (0, 1) by decide, map_add, hq, zero_add]
    have fac (x : ℤ × ℤ) : l (q.hom x) = x.1 * x.2 :=
      ConcreteCategory.congr_hom hl x
    have hc := fac (1, 1)
    rw [he, fac] at hc
    norm_num at hc
