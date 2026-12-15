import OMAStatements.S_mo_274979
import Mathlib

/-!
Use sign reversal on the contracted ray. For the examples take coordinate rays
and let the positive quadrant on the flipped side define semiampleness.
-/

open OMA.S_mo_274979 in
theorem OMA.solution : type_of% @OMA.S_mo_274979.main := by
  refine ⟨fun F => ⟨?_, F.D1_pos_C2plus.le⟩, ?_, ?_, ?_⟩
  · rw [F.flip_sign_reversal, F.D1_contracts_C1, mul_zero]
  · intro F D h k
    refine ⟨F.ampleX_implies_baseLocusInR D ⟨h, k⟩, fun s => ?_⟩
    have e := (F.semiAmplePlus_implies_nefPlus D s).1
    rw [F.flip_sign_reversal] at e
    exact (mul_neg_of_neg_of_pos (neg_neg_of_pos F.flipScale_pos) h).not_ge e
  · intro F D h k
    apply F.amplePlus_implies_semiAmplePlus
    rw [F.flip_sign_reversal]
    exact ⟨mul_pos_of_neg_of_neg (neg_neg_of_pos F.flipScale_pos) h, k⟩
  · let F : Rank2FlipData :=
      ⟨(0,1), (1,0), (-1,0), (0,1), (0,1), 1, by decide, by decide,
       by decide, by decide, by intro D; simp [pair],
       fun D => 0 < pair D (-1,0) ∧ 0 < pair D (0,1),
       fun _ h => ⟨h.1.le, h.2.le⟩, fun _ h => h, fun _ => True, fun _ _ => trivial⟩
    refine ⟨F, (1,1), (-1,-1), (-1,1), ?_⟩
    norm_num [F, pair]
