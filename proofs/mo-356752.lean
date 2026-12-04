import OMAStatements.S_mo_356752
import Mathlib

/-!
Subtracting scalar matrices does not change a commutator, so both curvatures contain the same
commutator `Cx * Cy - Cy * Cx`. Hence `FB - FA = -da • 1 + (tr dC / 2) • 1`, which is the second
claim after inserting the two degree relations; the third claim is the second one applied to a
vector. The trace of `FA` vanishes because the trace of a commutator is zero and the trace of the
identity of size two is `2`.
-/

theorem OMA.solution : type_of% @OMA.S_mo_356752.main := by
  intro Cx Cy dC ax ay da omega degL degV h1 h2 Ax Ay FA Bx By FB
  have comm : ∀ (X Y : Matrix (Fin 2) (Fin 2) ℂ) (p q : ℂ),
      (X - p • (1 : Matrix (Fin 2) (Fin 2) ℂ)) * (Y - q • (1 : Matrix (Fin 2) (Fin 2) ℂ))
        - (Y - q • (1 : Matrix (Fin 2) (Fin 2) ℂ)) * (X - p • (1 : Matrix (Fin 2) (Fin 2) ℂ))
        = X * Y - Y * X := by
    intro X Y p q
    simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul,
      Matrix.mul_one]
    module
  have hAB : Ax * Ay - Ay * Ax = Cx * Cy - Cy * Cx := comm Cx Cy _ _
  have hBB : Bx * By - By * Bx = Cx * Cy - Cy * Cx := comm Cx Cy _ _
  have t2 : FB = FA - ((degL : ℂ) * omega) • (1 : Matrix (Fin 2) (Fin 2) ℂ)
      + ((degV : ℂ) / 2 * omega) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
    show dC - da • (1 : Matrix (Fin 2) (Fin 2) ℂ) + (Bx * By - By * Bx)
      = dC - (dC.trace / 2) • (1 : Matrix (Fin 2) (Fin 2) ℂ) + (Ax * Ay - Ay * Ax)
        - ((degL : ℂ) * omega) • (1 : Matrix (Fin 2) (Fin 2) ℂ)
        + ((degV : ℂ) / 2 * omega) • (1 : Matrix (Fin 2) (Fin 2) ℂ)
    rw [hAB, hBB, h1, h2]
    module
  refine ⟨?_, t2, ?_⟩
  · show (dC - (dC.trace / 2) • (1 : Matrix (Fin 2) (Fin 2) ℂ) + (Ax * Ay - Ay * Ax)).trace = 0
    rw [Matrix.trace_add, Matrix.trace_sub, Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_one,
      Matrix.trace_mul_comm Ax Ay, Fintype.card_fin, smul_eq_mul]
    push_cast
    ring
  · intro s
    rw [t2, Matrix.add_mulVec, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec,
      Matrix.one_mulVec]
