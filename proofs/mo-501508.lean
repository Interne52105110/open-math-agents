import OMAStatements.S_mo_501508
import Mathlib

/-!
Iterating x ↦ x + 3x(x²+1) gains a factor of five in the error.
After casting into the given ring this gives an exact square root of minus one.
-/

open OMA.S_mo_501508 in
theorem OMA.solution : type_of% @OMA.S_mo_501508.main := by
  refine ⟨?_, ⟨(1,0,1), by norm_num, by norm_num [minus]⟩, ?_⟩
  · rintro ⟨x,y,z⟩ h
    change x^2 + y^2 + z^2 = 0 at h
    have hx : x = 0 := by nlinarith [sq_nonneg y, sq_nonneg z]
    have hy : y = 0 := by nlinarith [sq_nonneg x, sq_nonneg z]
    have hz : z = 0 := by nlinarith [sq_nonneg x, sq_nonneg y]
    subst x y z
    rfl
  · let u : ℕ → ℤ := fun n => Nat.rec 2 (fun _ x => x + 3*x*(x^2+1)) n
    have step (n : ℕ) : u (n+1) = u n + 3*u n*(u n^2+1) := rfl
    have hd (n : ℕ) : (5 : ℤ)^(n+1) ∣ u n ^ 2 + 1 := by
      induction n with
      | zero => exact ⟨1, by change (2 : ℤ)^2 + 1 = 5^1 * 1; norm_num⟩
      | succ n ih =>
        obtain ⟨k,hk⟩ := ih
        rw [step]
        refine ⟨k * ((6 + 9 * u n^2) * (5^n * k) - 1), ?_⟩
        calc
          _ = (u n^2+1) * ((6+9*u n^2)*(u n^2+1)-5) := by ring
          _ = _ := by rw [hk]; ring
    refine ⟨u, rfl, fun n => ⟨?_, ?_⟩⟩
    · rw [step, add_sub_cancel_left]
      exact dvd_mul_of_dvd_right (hd n) _
    · intro A _ h
      let a : A := Int.cast (u n)
      have ha : a^2 + 1 = 0 := by
        obtain ⟨k,hk⟩ := hd n
        have he := congrArg (Int.cast : ℤ → A) hk
        push_cast at he
        rw [h, zero_mul] at he
        exact he
      change ∀ p : A × A × A, scaleZ (-a) (scaleZ a p) = p ∧
        scaleZ a (scaleZ (-a) p) = p ∧ minus (scaleZ a p) = plus p ∧
        plus (scaleZ (-a) p) = minus p
      rintro ⟨x,y,z⟩
      simp only [scaleZ, minus, plus, Prod.mk.injEq, true_and]
      refine ⟨?_, ?_, ?_, ?_⟩
      · linear_combination -z * ha
      · linear_combination -z * ha
      · linear_combination -z^2 * ha
      · linear_combination z^2 * ha
