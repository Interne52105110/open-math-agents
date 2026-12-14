import OMAStatements.S_mo_337929
import Mathlib

/-!
Work on nonzero representatives. A linear map preserving each line is scalar,
and invertibility rules out the zero scalar.
-/

open OMA.S_mo_337929 Projectivization in
theorem OMA.solution : type_of% @OMA.S_mo_337929.main := by
  intro n hn
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have nz (A : Matrix.GeneralLinearGroup (Fin n) ℂ) (v : Fin n → ℂ) (hv : v ≠ 0) :
      A.val.mulVec v ≠ 0 := by
    intro he
    apply hv
    have e := congrArg (Matrix.mulVec A.inv) he
    simpa [Matrix.mulVec_mulVec, A.inv_val] using e
  have act (A : Matrix.GeneralLinearGroup (Fin n) ℂ) (v : Fin n → ℂ) (hv : v ≠ 0) :
      glAct A (mk ℂ v hv) = mk ℂ (A.val.mulVec v) (nz A v hv) := rfl
  refine ⟨?_, ?_, ?_⟩
  · intro p
    induction p using Projectivization.ind with | _ v hv =>
      rw [act, mk_eq_mk_iff']
      exact ⟨1, by simp⟩
  · intro A B p
    induction p using Projectivization.ind with | _ v hv =>
      simp only [act, mk_eq_mk_iff']
      exact ⟨1, by simp [Matrix.mulVec_mulVec]⟩
  · intro A
    constructor
    · intro h
      let f := Matrix.mulVecLin A.val
      obtain ⟨a, ha⟩ := f.exists_eq_smul_id_of_forall_notLinearIndependent fun v => by
        by_cases hv : v = 0
        · simp [hv, linearIndependent_fin2]
        · simpa [LinearIndependent.pair_iff' hv, act, mk_eq_mk_iff'] using!
            h (mk ℂ v hv)
      have he : A.val = a • (1 : Matrix (Fin n) (Fin n) ℂ) := by
        apply Matrix.ext_of_mulVec_single
        intro i
        rw [Matrix.smul_mulVec, Matrix.one_mulVec]
        exact DFunLike.congr_fun ha (Pi.single i 1)
      have hne : a ≠ 0 := by
        intro hz
        exact A.ne_zero (by rw [he, hz, zero_smul])
      exact ⟨Units.mk0 a hne, he⟩
    · rintro ⟨c, hc⟩ p
      induction p using Projectivization.ind with | _ v hv =>
        rw [act, mk_eq_mk_iff']
        exact ⟨c.val, by rw [hc, Matrix.smul_mulVec, Matrix.one_mulVec]⟩
