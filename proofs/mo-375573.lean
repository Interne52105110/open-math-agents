import OMAStatements.S_mo_375573
import Mathlib

/-!
Reduce modulo the level. The last-row condition defines a submonoid in a finite group, hence is closed under inversion. Its preimage contains the reduction kernel.
-/

theorem OMA.solution : type_of% @OMA.S_mo_375573.main := by
  intro N hN
  have : NeZero N := ⟨by omega⟩
  let S : Submonoid (Matrix.SpecialLinearGroup (Fin 3) (ZMod N)) :=
    { carrier := {M | M.1 2 0 = 0 ∧ M.1 2 1 = 0}
      one_mem' := by
        change (1 : Matrix (Fin 3) (Fin 3) (ZMod N)) 2 0 = 0 ∧ (1 : Matrix (Fin 3) (Fin 3) (ZMod N)) 2 1 = 0
        simp
      mul_mem' := by
        intro A B ha hb
        obtain ⟨ha0, ha1⟩ := ha
        obtain ⟨hb0, hb1⟩ := hb
        change (A.1 * B.1) 2 0 = 0 ∧ (A.1 * B.1) 2 1 = 0
        simp [Matrix.mul_apply, Fin.sum_univ_succ, ha0, ha1, hb0, hb1] }
  let H : Subgroup (Matrix.SpecialLinearGroup (Fin 3) (ZMod N)) :=
    { S with
      inv_mem' := by
        intro a ha
        have he : a⁻¹ = a ^ (orderOf a - 1) := by
          apply inv_eq_of_mul_eq_one_right
          rw [← pow_succ', Nat.sub_add_cancel (orderOf_pos a), pow_orderOf_eq_one]
        rw [he]
        exact S.pow_mem ha _ }
  let f := Matrix.SpecialLinearGroup.map (n := Fin 3) (Int.castRingHom (ZMod N))
  refine ⟨H.comap f, ?_, Subgroup.finiteIndex_of_le (H := f.ker) ?_⟩
  · intro M
    change ((M.1 2 0 : ℤ) : ZMod N) = 0 ∧ ((M.1 2 1 : ℤ) : ZMod N) = 0 ↔ _
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd, ZMod.intCast_zmod_eq_zero_iff_dvd]
  · intro M hM
    change f M ∈ H
    rw [MonoidHom.mem_ker.mp hM]
    exact H.one_mem
