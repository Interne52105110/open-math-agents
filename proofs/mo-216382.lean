import OMAStatements.S_mo_216382
import Mathlib

/-!
Part 1 is a formal consequence of the structure fields: in any abelian group
`-(a + b) + b = -a`, which gives `E² = -σ*C + (deg N) j_*(f)`, and the intersection
numbers follow from additivity of the pairings.  Part 2 is a finite computation in the
explicit six-dimensional ring: the ring axioms are polynomial identities componentwise
and the concrete products are evaluated.
-/

open OMA.S_mo_216382 in
theorem OMA.solution : type_of% @OMA.S_mo_216382.main := by
  have key : ∀ (G : AbGrp) (a b : G.Carrier),
      G.add (G.neg (G.add a b)) b = G.neg a := by
    intro G a b
    have h1 : G.add a (G.add (G.neg (G.add a b)) b) = G.zero := by
      rw [G.add_comm (G.neg (G.add a b)) b, ← G.add_assoc, G.add_neg]
    calc G.add (G.neg (G.add a b)) b
        = G.add G.zero (G.add (G.neg (G.add a b)) b) := (G.zero_add _).symm
      _ = G.add (G.add a (G.neg a)) (G.add (G.neg (G.add a b)) b) := by rw [G.add_neg]
      _ = G.add (G.neg a) (G.add a (G.add (G.neg (G.add a b)) b)) := by
          rw [G.add_comm a (G.neg a), G.add_assoc]
      _ = G.add (G.neg a) G.zero := by rw [h1]
      _ = G.neg a := by rw [G.add_comm, G.zero_add]
  refine ⟨?_, ?_⟩
  · intro B
    have hS : B.sigmaStarC =
        B.A1Xtilde.add (B.jPush B.xi) (B.A1Xtilde.smul B.degN (B.jPush B.fE)) := by
      rw [B.sigmaStarC_eq, B.c1Q_eq, B.jPush_add, B.jPush_smul]
    have hE2 : B.E2 = B.A1Xtilde.add (B.A1Xtilde.neg B.sigmaStarC)
        (B.A1Xtilde.smul B.degN (B.jPush B.fE)) := by
      rw [hS, B.E2_eq, B.jPush_neg]
      exact (key _ _ _).symm
    have hI : B.intE B.sigmaStarC = 0 := by
      rw [hS, B.intE_add, B.intE_smul, B.intE_jPush_xi, B.intE_jPush_fE, mul_neg_one,
        add_neg_cancel]
    refine ⟨hE2, hI, ?_, ?_⟩
    · rw [B.E2_eq, B.jPush_neg, B.intE_neg, B.intE_jPush_xi]
    · intro dC
      refine ⟨?_, ?_, ?_⟩
      · rw [hE2, B.intPullDiv_add, B.intPullDiv_neg, B.intPullDiv_smul,
          B.intPullDiv_sigmaStarC, B.intPullDiv_f, mul_zero, add_zero]
      · rw [B.intE_smul, B.intE_jPush_fE, mul_neg_one]
      · rw [B.intPullDiv_smul, B.intPullDiv_f, mul_zero]
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, rfl, rfl, rfl, rfl, rfl, ?_⟩
    · rintro ⟨a0, a1, a2, a3, a4, a5⟩ ⟨b0, b1, b2, b3, b4, b5⟩ ⟨c0, c1, c2, c3, c4, c5⟩
      simp only [blAdd]
      congr 1 <;> ring
    · rintro ⟨a0, a1, a2, a3, a4, a5⟩ ⟨b0, b1, b2, b3, b4, b5⟩
      simp only [blAdd]
      congr 1 <;> ring
    · rintro ⟨a0, a1, a2, a3, a4, a5⟩
      simp only [blAdd, blZero]
      congr 1 <;> ring
    · rintro ⟨a0, a1, a2, a3, a4, a5⟩
      simp only [blAdd, blNeg, blZero]
      congr 1 <;> ring
    · rintro ⟨a0, a1, a2, a3, a4, a5⟩ ⟨b0, b1, b2, b3, b4, b5⟩ ⟨c0, c1, c2, c3, c4, c5⟩
      simp only [blMul]
      congr 1 <;> ring
    · rintro ⟨a0, a1, a2, a3, a4, a5⟩ ⟨b0, b1, b2, b3, b4, b5⟩
      simp only [blMul]
      congr 1 <;> ring
    · rintro ⟨a0, a1, a2, a3, a4, a5⟩
      simp only [blMul, blOne]
      congr 1 <;> ring
    · rintro ⟨a0, a1, a2, a3, a4, a5⟩ ⟨b0, b1, b2, b3, b4, b5⟩ ⟨c0, c1, c2, c3, c4, c5⟩
      simp only [blMul, blAdd]
      congr 1 <;> ring
    · intro h
      exact absurd (congrArg ChowBlLineP3.cf h) (by decide)
