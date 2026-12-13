import OMAStatements.S_mo_248848
import Mathlib

/-!
Lift invariant forms through exactness and use injectivity to check the
cocycle identity. Subtract a lifted coboundary to get an invariant primitive.
-/

open OMA.S_mo_248848 in
theorem OMA.solution : type_of% @OMA.S_mo_248848.main := by
  intro G V A B C _ _ _ _ _ _ _ _ _ i d e hi hd _ inj ex ey ac Rel
  have di (v : V) : d (i v) = 0 := (ex _).mpr ⟨v, rfl⟩
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro c
    constructor
    · rintro ⟨hc, h⟩
      obtain ⟨v, rfl⟩ := (ex c).mp h
      exact ⟨v, fun g => inj ((hi g v).trans (hc g)), rfl⟩
    · rintro ⟨v, hv, rfl⟩
      exact ⟨fun g => by rw [← hi, hv], di v⟩
  · intro a ha h
    obtain ⟨f, rfl⟩ := (ey a).mp h
    have H (g : G) : ∃ v, i v = g • f - f :=
      (ex _).mp (by rw [map_sub, hd, ha, sub_self])
    choose z hz using H
    refine ⟨z, ?_, f, rfl, hz⟩
    intro g k
    apply inj
    rw [map_add, hi, hz, hz, hz, mul_smul, smul_sub]
    abel
  · intro z hz
    have H : IsCocycle (fun g => i (z g)) := by
      intro g k
      dsimp only
      rw [hz, map_add, hi]
    obtain ⟨f, hf⟩ := ac _ H
    refine ⟨d f, ?_, (ey _).mpr ⟨f, rfl⟩, f, rfl, hf⟩
    intro g
    apply sub_eq_zero.mp
    rw [← hd, ← map_sub, ← hf g, di]
  · rintro a b z w ⟨f, rfl, hf⟩ ⟨k, rfl, hk⟩
    refine ⟨f + k, map_add d f k, ?_⟩
    intro g
    rw [map_add, hf, hk, smul_add]
    abel
  · rintro a b z w ⟨f, rfl, hf⟩ ⟨k, rfl, hk⟩
    constructor
    · rintro ⟨u, hu, du⟩
      obtain ⟨v, hv⟩ := (ex (f - k - u)).mp (by rw [map_sub, map_sub, du, sub_self])
      refine ⟨v, fun g => inj ?_⟩
      rw [map_sub, map_sub, hf, hk, hi, hv, smul_sub, smul_sub, hu]
      abel
    · rintro ⟨v, hv⟩
      refine ⟨f - k - i v, ?_, by rw [map_sub, map_sub, di, sub_zero]⟩
      intro g
      have h := congrArg i (hv g)
      rw [map_sub, map_sub, hf, hk, hi] at h
      rw [smul_sub, smul_sub]
      linear_combination (norm := abel) h
