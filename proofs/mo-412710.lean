import OMAStatements.S_mo_412710
import Mathlib

/-!
Use basis coordinates to identify the finite table orbit with the group orbit.
Two orbits sharing a minimum intersect, and translating the input preserves the orbit.
-/

open OMA.S_mo_412710 in
theorem OMA.solution : type_of% @OMA.S_mo_412710.main := by
  intro G V _ _ _ n b ρ
  classical
  constructor
  · exact ⟨(Set.range (actionMatrix b ρ)).toFinset, fun A => Set.mem_toFinset⟩
  intro t ht
  have act (g : G) (x : V) :
      Matrix.mulVec (actionMatrix b ρ g) (b.equivFun x) = b.equivFun (ρ g x) := by
    have e : actionMatrix b ρ g = LinearMap.toMatrix b b (ρ g) := by
      ext i j
      exact (LinearMap.toMatrix_apply b b (ρ g) i j).symm
    rw [e]
    simpa only [Module.Basis.equivFun_apply] using
      LinearMap.toMatrix_mulVec_repr b b (ρ g) x
  have orbit (x : V) (y : Coordinates n) :
      y ∈ orbitFromTable t (b.equivFun x) ↔ ∃ g, b.equivFun (ρ g x) = y := by
    rw [orbitFromTable, Finset.mem_insert, Finset.mem_image]
    constructor
    · rintro (rfl | ⟨A, hA, rfl⟩)
      · exact ⟨1, by simp⟩
      obtain ⟨g,rfl⟩ := (ht A).mp hA
      exact ⟨g, (act g x).symm⟩
    · rintro ⟨g,rfl⟩
      exact Or.inr ⟨_, (ht _).mpr ⟨g,rfl⟩, act g x⟩
  have rep (x : V) : ∃ g, b.equivFun (ρ g x) = representative t (b.equivFun x) := by
    apply (orbit x _).mp
    let _ := coordinateOrder n
    exact Finset.min'_mem _ _
  refine ⟨orbit, rep, ?_⟩
  intro x y
  constructor
  · intro h
    obtain ⟨g,hg⟩ := rep x
    obtain ⟨k,hk⟩ := rep y
    have e := b.equivFun.injective (hg.trans (h.trans hk.symm))
    exact ⟨k⁻¹ * g, by rw [map_mul, Module.End.mul_apply, e, ← Module.End.mul_apply,
      ← map_mul, inv_mul_cancel, map_one]; rfl⟩
  · rintro ⟨g,rfl⟩
    have e : orbitFromTable t (b.equivFun x) = orbitFromTable t (b.equivFun (ρ g x)) := by
      ext z
      rw [orbit, orbit]
      constructor
      · rintro ⟨k,rfl⟩
        exact ⟨k * g⁻¹, by rw [← Module.End.mul_apply, ← map_mul, inv_mul_cancel_right]⟩
      · rintro ⟨k,rfl⟩
        exact ⟨k * g, by rw [map_mul, Module.End.mul_apply]⟩
    unfold representative
    congr 1
