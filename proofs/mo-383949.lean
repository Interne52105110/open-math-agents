import OMAStatements.S_mo_383949
import Mathlib

/-!
The two restrictions kill the Euler factors, so exactness gives a multiple.
The test pullback forces its integer coefficient to be one.
-/

open OMA.S_mo_383949 in
theorem OMA.solution : type_of% @OMA.S_mo_383949.main := by
  have multiple : ∀ (R : Type) [CommRing R] (H : CohomGrading R)
      (S₁ S₂ S : Type) [CommRing S₁] [CommRing S₂] [CommRing S]
      (A : GysinData H S₁) (B : GysinData H S₂) (G : GysinData H S),
      GysinSumCover A B G → ∃ c, H.deg c 0 ∧ A.euler * B.euler = c * G.euler := by
    intro R _ H S₁ S₂ S _ _ _ A B G C
    apply G.gysin_exact
    · rw [C.rank_eq, mul_add]
      exact H.deg_mul A.euler_deg B.euler_deg
    · rw [map_mul]
      apply C.cup_vanish
      · rw [C.res₁_comp, A.pull_euler]
      · rw [C.res₂_comp, B.pull_euler]
  refine ⟨multiple, ?_, ?_⟩
  · intro R _ H S _ G sec h
    exact (h G.euler).symm.trans (by rw [G.pull_euler, map_zero])
  · intro R _ H S₁ S₂ S _ _ _ A B G C ints T _ f hf inj X _ g
    obtain ⟨c, hc, e⟩ := multiple R H S₁ S₂ S A B G C
    obtain ⟨k, rfl⟩ := ints c hc
    have hk : k - 1 = 0 := by
      apply inj
      rw [Int.cast_sub, Int.cast_one, sub_mul, one_mul, sub_eq_zero,
        ← map_intCast f, ← map_mul, ← e, map_mul, ← hf]
    rw [← map_mul, e, sub_eq_zero.mp hk, Int.cast_one, one_mul]
