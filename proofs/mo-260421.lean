import OMAStatements.S_mo_260421
import Mathlib

/-!
Conjugation negates the imaginary part. Multiplication by I recovers the real part.
-/

theorem OMA.solution : type_of% @OMA.S_mo_260421.main := by
  intro V _ _ H hs ha hc E
  have skew (u v : V) : E v u = -E u v := by
    change (H v u).im = -(H u v).im
    rw [hc u v]
    rfl
  have scale (r : ℝ) (u v : V) : E ((r : ℂ) • u) v = r * E u v := by
    unfold E
    rw [hs]
    simp
  have add (u w v : V) : E (u + w) v = E u v + E w v := by
    simp [E, ha]
  refine ⟨fun u => by linarith [skew u u], skew, scale, add, ?_, ?_, ?_⟩
  · intro r u v
    rw [skew, scale, skew u v, mul_neg, neg_neg]
  · intro u v w
    rw [skew, add, skew u v, skew u w]
    abel
  · intro u v
    apply Complex.ext <;> simp [E, hs]
