import OMAStatements.S_mo_489671
import Mathlib

/-!
Expand the symmetric identities using the two Leibniz rules. For the skew case,
put a determinant bracket on a square-zero ideal and combine three evaluations
in a product algebra to force inconsistent coefficient equations.
-/

theorem OMA.solution : type_of% @OMA.S_mo_489671.main := by
  constructor
  · intro A _ _ B hs hd
    have hl (x y z : A) : B (x*y) z = x * B y z + y * B x z := by
      rw [hs, hd, hs z y, hs z x]
    constructor
    · intro x y z
      rw [neg_smul, ← smul_neg, ← smul_add, ← smul_add]
      have he : -B (x*y) z + B (x*z) y + B (y*z) x = (2 : ℚ) • (B x y * z) := by
        rw [hl, hl, hl, hs z y, hs z x, hs y x, two_smul]
        ring
      rw [he, smul_smul]
      norm_num
    · intro a b c d
      simp only [hl, hd, hs d a, hs d b, hs d c, hs c a, hs c b, hs b a]
      ring
  · let B : (Fin 3 → TrivSqZeroExt ℚ (ℚ × ℚ)) → (Fin 3 → TrivSqZeroExt ℚ (ℚ × ℚ)) → (Fin 3 → TrivSqZeroExt ℚ (ℚ × ℚ)) := fun f g i =>
      TrivSqZeroExt.inr ((f i).snd.1 * (g i).snd.2 - (f i).snd.2 * (g i).snd.1, 0)
    refine ⟨(Fin 3 → TrivSqZeroExt ℚ (ℚ × ℚ)), inferInstance, inferInstance, B, ?_, ?_, ?_, ?_⟩
    · intro a b
      funext i
      apply TrivSqZeroExt.ext
      · simp [B]
      · apply Prod.ext <;> simp [B]
        ring
    · intro a b c
      funext i
      apply TrivSqZeroExt.ext
      · simp [B]
      · apply Prod.ext <;> simp [B, smul_eq_mul]
        ring
    · intro a b c
      funext i
      apply TrivSqZeroExt.ext
      · simp [B]
      · apply Prod.ext <;> simp [B]
        ring
    · let u : TrivSqZeroExt ℚ (ℚ × ℚ) := TrivSqZeroExt.inr (1, 0)
      let v : TrivSqZeroExt ℚ (ℚ × ℚ) := TrivSqZeroExt.inr (0, 1)
      refine ⟨![u,u,1], ![v,1,u], ![1,v,v], ?_⟩
      intro a b c h
      have he (i : Fin 3) := congrArg (fun f : (Fin 3 → TrivSqZeroExt ℚ (ℚ × ℚ)) => (f i).snd.1) h
      have e0 := he 0
      have e1 := he 1
      have e2 := he 2
      simp [B, u, v, smul_eq_mul] at e0 e1 e2
      linarith
