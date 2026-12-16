import OMAStatements.S_mo_223752
import Mathlib

/-!
Factor the tame exponent through the determinant. The degree constraint
makes the Cremona substitution involutive. Compute the ramification
tests separately for each of the five divisors.
-/

open OMA.S_mo_223752 in
theorem OMA.solution : type_of% @OMA.S_mo_223752.main := by
  have det (a b c d p q r s : ℤ) (h : p*s - q*r = 1) :
      tameExp a b c d p q r s = b*c - a*d := by
    unfold tameExp
    linear_combination (b*c - a*d) * h
  constructor
  · refine ⟨det, ?_, ?_, ?_, ?_⟩
    · simp [TameRamified, tameExp]
    · simp [TameRamified, tameExp]
    · intro m p q r s hm h
      unfold TameRamified
      rw [det _ _ _ _ _ _ _ _ h]
      intro hd
      have hh : (m : ℤ) ∣ (1 : ℤ) := by
        exact dvd_neg.mp (show (m : ℤ) ∣ -(1 : ℤ) from hd)
      have hn : m ∣ 1 := by exact_mod_cast hh
      have := Nat.le_of_dvd Nat.one_pos hn
      omega
    · intro m a b c d p q r s h hd
      unfold TameRamified
      rw [det _ _ _ _ _ _ _ _ h, ← neg_sub, dvd_neg]
      exact not_not_intro hd
  · refine ⟨?_, by decide, ?_, by decide, by decide, ?_, ?_, rfl, by decide⟩
    · rintro ⟨x,y,z,l,c⟩ h
      simp only [RatFun5.deg, cremonaPullbackFun, RatFun5.mk.injEq] at *
      repeat' constructor
      all_goals omega
    · intro D
      cases D <;> decide
    · intro D
      cases D <;> decide
    · intro D
      cases D <;> decide
