import OMAStatements.S_mo_488011
import Mathlib

/-!
Apply the sphere triangle to the negative bundle. Rotate and shift it,
then specialize the resulting identities to each rank.
-/

open OMA.S_mo_488011 in
theorem OMA.solution : type_of% @OMA.S_mo_488011.main := by
  have tri : (∀ (S : StableCat) (T : ThomSystem S) (r : Int) (F : MadsenTillmannFamily T r) (d : Nat),
      S.DistTri (S.shift (-r) (MT F d)) (MT F (d + 1)) (T.suspInf (F.B (d + 1))) ∧
      S.DistTri (MT F (d + 1)) (T.suspInf (F.B (d + 1))) (S.shift (1 - r) (MT F d)) ∧
      S.DistTri (S.shift (r - 1) (T.suspInf (F.B (d + 1)))) (MT F d) (S.shift r (MT F (d + 1)))) := by
    intro S T r F d
    have h := F.sphere_thom_tri d (T.negB (F.gamma (d + 1)))
    rw [F.pull_neg_gamma, T.Th_triv, T.add_neg_zero, T.Th_zero] at h
    refine ⟨h, ?_, ?_⟩
    · simpa only [S.shift_add, sub_eq_add_neg, MT] using S.rot_right h
    · simpa only [S.shift_add, sub_eq_add_neg, add_neg_cancel, S.shift_zero, MT] using
        S.shift_tri r (S.rot_left h)
  refine ⟨tri, ?_, ?_, ?_⟩
  · intro S T F d
    simpa only [sub_self, S.shift_zero] using (tri S T 1 F d).2
  · intro S T F d
    exact (tri S T 2 F d).2
  · intro S T F d
    exact (tri S T 4 F d).2
