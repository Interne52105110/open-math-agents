import OMAStatements.S_mo_136616
import Mathlib

/-!
A `k`-algebra map out of `k[ε]` is determined by the image of `ε`, which squares to zero.
In a reduced ring it must be `0`. In `k[ε]` it must be of the form `r • ε`, and every such
choice works (`DualNumber.lift`), giving `(k[ε] →ₐ[k] k[ε]) ≃ k`. Maps out of `k` form a
subsingleton, while `k` has two distinct elements.
-/

theorem OMA.solution : type_of% @OMA.S_mo_136616.main := by
  intro k _
  have part3 : Nonempty ((DualNumber k →ₐ[k] DualNumber k) ≃ k) := by
    refine ⟨{ toFun := fun f => (f DualNumber.eps).snd
              invFun := fun r => DualNumber.lift (R := k) (A := k) (B := DualNumber k)
                ⟨(Algebra.ofId k (DualNumber k), r • DualNumber.eps),
                  by rw [smul_mul_smul_comm, DualNumber.eps_mul_eps, smul_zero],
                  fun _ => Commute.all _ _⟩
              left_inv := ?_
              right_inv := ?_ }⟩
    · intro f
      have hsq : f DualNumber.eps * f DualNumber.eps = 0 := by
        rw [← map_mul, DualNumber.eps_mul_eps, map_zero]
      have hfst : (f DualNumber.eps).fst = 0 := by
        have h := congrArg TrivSqZeroExt.fst hsq
        rw [TrivSqZeroExt.fst_mul, TrivSqZeroExt.fst_zero] at h
        exact mul_self_eq_zero.mp h
      apply DualNumber.algHom_ext
      rw [DualNumber.lift_apply_eps]
      refine TrivSqZeroExt.ext ?_ ?_
      · rw [hfst]
        simp
      · simp
    · intro r
      simp
  refine ⟨?_, inferInstance, part3, ?_⟩
  · intro S _ _ _ f
    have hf0 : f DualNumber.eps = 0 := by
      refine IsNilpotent.eq_zero ⟨2, ?_⟩
      rw [pow_two, ← map_mul, DualNumber.eps_mul_eps, map_zero]
    refine ⟨hf0, ?_⟩
    apply DualNumber.algHom_ext
    rw [hf0, AlgHom.comp_apply]
    exact (map_zero (Algebra.ofId k S)).symm
  · rintro ⟨e⟩
    obtain ⟨g⟩ := part3
    have : Subsingleton k := (e.trans g).symm.subsingleton
    exact zero_ne_one (Subsingleton.elim (0 : k) 1)
