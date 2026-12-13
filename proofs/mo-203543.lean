import OMAStatements.S_mo_203543
import Mathlib

/-!
Cancel adjacent involutions and induct on the power.
Use quotient representatives for uniqueness and the quotient lift for existence.
-/

theorem OMA.solution : type_of% @OMA.S_mo_203543.main := by
  constructor
  · intro A _ _ u v hu hv hU hV
    refine ⟨?_, ?_, by rw [star_mul, hu, hv], ?_⟩
    · rw [mul_assoc, ← mul_assoc v, hV, one_mul, hU]
    · rw [mul_assoc, ← mul_assoc u, hU, one_mul, hV]
    · intro n
      induction n with
      | zero => simp [hU]
      | succ n ih =>
        rw [pow_succ, pow_succ, ← mul_assoc, ← mul_assoc _ u v, ih, mul_assoc]
  · intro A B _ _ I
    constructor
    · intro f g h
      apply RingHom.ext
      intro x
      obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
      exact DFunLike.congr_fun (congrArg Subtype.val h) a
    · rintro ⟨f, hf⟩
      exact ⟨Ideal.Quotient.lift I f hf, Subtype.ext (RingHom.ext fun _ => rfl)⟩
