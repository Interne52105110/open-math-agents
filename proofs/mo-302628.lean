import OMAStatements.S_mo_302628
import Mathlib

/-!
Check the group and matrix laws by the two cosets. A common eigenvector must
have both coordinates nonzero by the action of j, so Gaussian cancellation
forces the character to equal its conjugate.
-/

set_option maxHeartbeats 1000000 in
open OMA.S_mo_302628 in
theorem OMA.solution : type_of% @OMA.S_mo_302628.main := by
  have right {G : Type} (c : ConjAbGrp G) (x : G) : c.mul x c.one = x :=
    (c.mul_comm _ _).trans (c.one_mul _)
  have cone {G : Type} (c : ConjAbGrp G) : c.conj c.one = c.one := by
    calc
      _ = c.conj (c.mul c.negOne c.negOne) := congrArg c.conj c.negOne_sq.symm
      _ = _ := by rw [c.conj_mul, c.conj_negOne, c.negOne_sq]
  have inv1 {G : Type} (c : ConjAbGrp G) : c.inv c.one = c.one :=
    (right c _).symm.trans (c.inv_mul _)
  have ga (x y z : GaussInt) : gMul (gMul x y) z = gMul x (gMul y z) := by
    simp [gMul]
    constructor <;> ring
  have gc (x y : GaussInt) : gMul x y = gMul y x := by
    simp [gMul]
    constructor <;> ring
  have go (x : GaussInt) : gMul gOne x = x := by simp [gMul, gOne]
  have og (x : GaussInt) : gMul x gOne = x := (gc _ _).trans (go _)
  have cancel (x y z : GaussInt) (hz : z ≠ gZero) (e : gMul x z = gMul y z) : x = y := by
    have hn : z.1*z.1 + z.2*z.2 ≠ 0 := by
      intro h
      apply hz
      apply Prod.ext
      · change z.1 = 0
        nlinarith [sq_nonneg z.2]
      · change z.2 = 0
        nlinarith [sq_nonneg z.1]
    simp only [gMul, Prod.mk.injEq] at e
    apply Prod.ext
    · apply mul_right_cancel₀ hn
      linear_combination z.1 * e.1 + z.2 * e.2
    · apply mul_right_cancel₀ hn
      linear_combination -z.2 * e.1 + z.1 * e.2
  have swap {G : Type} (c : ConjAbGrp G) (x y z : G) :
      c.mul x (c.mul y z) = c.mul y (c.mul x z) := by
    rw [← c.mul_assoc, c.mul_comm x y, c.mul_assoc]
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro G c u v w z
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · rcases u with ⟨_|_,x⟩ <;> rcases v with ⟨_|_,y⟩ <;> rcases w with ⟨_|_,t⟩ <;>
        simp [weilMul, c.conj_mul, c.conj_invol, c.conj_negOne, c.mul_assoc, swap c]
    · rcases u with ⟨_|_,x⟩ <;> simp [weilOne, weilMul, cone, c.one_mul]
    · rcases u with ⟨_|_,x⟩ <;>
        simp [weilOne, weilMul, weilInv, c.conj_mul, c.conj_negOne, c.conj_invol,
          c.mul_assoc, c.inv_mul, right, c.negOne_sq]
    · simp [weilJ, weilIncl, weilMul, cone, right]
    · simp [weilJ, weilIncl, weilMul, weilInv, inv1, cone, c.one_mul, right]
      rw [c.mul_comm (c.conj z), ← c.mul_assoc, c.negOne_sq, c.one_mul]
  · intro G c ψ h
    refine ⟨?_, ⟨?_, ?_⟩, fun _ => og _⟩
    · intro z
      have nz : ψ (weilJ c) ≠ gZero := by
        intro e
        have k := h.2 (weilInv c (weilJ c)) (weilJ c)
        have eq : weilMul c (weilInv c (weilJ c)) (weilJ c) = weilOne c := by
          simp [weilMul, weilInv, weilJ, weilOne, inv1, cone, right, c.conj_negOne, c.negOne_sq]
        rw [eq, h.1, e] at k
        simp [gOne, gMul, gZero] at k
      apply cancel _ _ _ nz
      rw [← h.2, gc, ← h.2]
      simp [weilJ, weilMul, weilIncl, right, c.one_mul, c.conj_invol]
    · exact (og _).trans h.1
    · intro u v
      have es : weilSgn (weilMul c u v) = gMul (weilSgn u) (weilSgn v) := by
        rcases u with ⟨_|_,x⟩ <;> rcases v with ⟨_|_,y⟩ <;> rfl
      dsimp only
      rw [h.2, es, ga, ga, ← ga (ψ v), gc (ψ v) (weilSgn u), ga]
  · intro G c χ h
    have sq : gMul (χ c.negOne) (χ c.negOne) = gOne := by rw [← h.2, c.negOne_sq, h.1]
    have twice (x) : gMul (χ c.negOne) (gMul (χ c.negOne) x) = x := by
      rw [← ga, sq, go]
    have gs (x y : GaussInt) :
        gMul x (gMul (χ c.negOne) y) = gMul (χ c.negOne) (gMul x y) := by
      rw [← ga, gc x (χ c.negOne), ga]
    have gn (x : GaussInt) : gMul (χ c.negOne) (gMul x (χ c.negOne)) = x := by
      rw [gc x (χ c.negOne), twice]
    have gz (x) : gMul gZero x = gZero := by simp [gMul, gZero]
    have zg (x) : gMul x gZero = gZero := (gc _ _).trans (gz _)
    have az (x) : gAdd gZero x = x := by simp [gAdd, gZero]
    have za (x) : gAdd x gZero = x := by simp [gAdd, gZero]
    refine ⟨⟨?_, ?_⟩, fun _ => rfl, ?_, ?_, ?_⟩
    · simp [indRep, weilOne, cone, h.1, matId]
    · rintro ⟨_|_,x⟩ ⟨_|_,y⟩ <;>
        simp [weilMul, indRep, matMul, c.conj_mul, c.conj_negOne, c.conj_invol,
          h.2, gz, zg, az, za, ga, Mat2G.mk.injEq] <;>
        rw [gs]
    · dsimp only
      rintro ⟨_|_,x⟩ <;>
        simp [matMul, matScale, indRep, weilSgn, gMul, gAdd, gZero, gOne, gNeg]
    · dsimp only
      constructor
      · simp [matMul, matId, gz, zg, az, za, sq, go]
      · rintro ⟨_|_,x⟩ <;>
          simp [matMul, indRep, conjChar, c.conj_invol, c.conj_negOne, gz, zg, az, za,
            go, og, ga, gn]
    · rintro ⟨z,hz⟩ ⟨x,y⟩ hn ev
      obtain ⟨l,hl⟩ := ev (weilJ c)
      simp only [weilJ, indRep, cone, h.1, og, matApply, gz, go, az, za, Prod.mk.injEq] at hl
      have hy : y ≠ gZero := by
        intro e
        exact hn (Prod.ext (hl.2.trans (by rw [e, zg])) e)
      have hx : x ≠ gZero := by
        intro e
        apply hy
        rw [← twice y, hl.1, e, zg, zg]
      obtain ⟨m,hm⟩ := ev (weilIncl z)
      simp only [weilIncl, indRep, matApply, gz, az, za, Prod.mk.injEq] at hm
      exact hz ((cancel _ _ _ hx hm.1).trans (cancel _ _ _ hy hm.2).symm)
  · exact ⟨⟨rfl, by decide⟩, 1, by decide⟩
