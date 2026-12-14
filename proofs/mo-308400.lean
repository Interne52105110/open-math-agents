import OMAStatements.S_mo_308400
import Mathlib

/-!
Choose a realizing vertex map for each homotopy class. Barycentric
coordinates on each face give uniqueness of its realization, hence an
injection into the finite function space. Singleton faces count vertices.
-/

open OMA.S_mo_308400 in
theorem OMA.solution : type_of% @OMA.S_mo_308400.main := by
  classical
  intro a b n m K L hK hL eK eL h
  let iK : K.vertices → K.faces := fun v => ⟨{v.val}, v.property⟩
  let iL : L.vertices → L.faces := fun v => ⟨{v.val}, v.property⟩
  have ik : Function.Injective iK := by
    intro x y he
    exact Subtype.ext (Finset.singleton_injective (congrArg Subtype.val he))
  have il : Function.Injective iL := by
    intro x y he
    exact Subtype.ext (Finset.singleton_injective (congrArg Subtype.val he))
  have : Finite K.faces := hK
  have : Finite L.faces := hL
  have : Finite K.vertices := Finite.of_injective iK ik
  have : Finite L.vertices := Finite.of_injective iL il
  have rep (c : SphereMapClasses n m) :
      ∃ (p : K.vertices → L.vertices) (g : C(Sphere n, Sphere m)),
        Realizes eK eL p g ∧ classOf g = c := by
    obtain ⟨f, rfl⟩ := Quotient.exists_rep c
    obtain ⟨p, g, _, hg, hf⟩ := h f
    exact ⟨p, g, hg, (Quotient.sound (s := sphereMapSetoid n m) hf).symm⟩
  choose p g hg he using rep
  have inj : Function.Injective p := by
    intro c d hcd
    have eq : g c = g d := by
      apply ContinuousMap.ext
      intro y
      obtain ⟨x, rfl⟩ := eK.surjective y
      obtain ⟨s, hs, hx⟩ := K.mem_space_iff.mp x.property
      obtain ⟨ι, fi, w, z, hw, hw', hz, hz'⟩ := mem_convexHull_iff_exists_fintype.mp hx
      have u := hg c s hs ι w z hz x hw hw' hz'
      rw [hcd] at u
      exact eL.symm.injective (Subtype.ext (u.trans (hg d s hs ι w z hz x hw hw' hz').symm))
    exact (he c).symm.trans ((congrArg classOf eq).trans (he d))
  have bound := Nat.card_le_card_of_injective p inj
  rw [Nat.card_fun] at bound
  have log := Nat.clog_le_of_le_pow bound
  exact ⟨Finite.of_injective p inj, bound, log,
    log.trans (Nat.card_le_card_of_injective iK ik)⟩
