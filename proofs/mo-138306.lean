import OMAStatements.S_mo_138306
import Mathlib

/-!
Use the discriminant identity for smoothness and the slope equation for closure.
Factor the cubic for torsion and evaluate the rational fibres directly.
-/

open OMA.S_mo_138306 in
theorem OMA.solution : type_of% @OMA.S_mo_138306.main := by
  have bez (A B x : ℚ) :
      (27 * B - 18 * A * x) * (x ^ 3 + A * x + B) +
      (6 * A * x ^ 2 - 9 * B * x + 4 * A ^ 2) * (3 * x ^ 2 + A) =
        4 * A ^ 3 + 27 * B ^ 2 := by ring
  have add (A B : ℚ) (P Q : Option (ℚ × ℚ)) :
      OnEC A B P → OnEC A B Q → OnEC A B (ecAdd A P Q) := by
    rintro hp hq
    rcases P with _ | ⟨x,y⟩
    · exact hq
    rcases Q with _ | ⟨u,v⟩
    · exact hp
    simp only [OnEC] at hp hq
    have line (m : ℚ) (hm : m^2 * (u-x) + 2*m*y = u^2+x*u+x^2+A) :
        OnEC A B (some (m^2-x-u, m*(x-(m^2-x-u))-y)) := by
      rw [OnEC]
      linear_combination hp + (m^2-2*x-u) * hm
    rw [ecAdd]
    split
    · rename_i e
      subst u
      split
      · trivial
      · rename_i hn
        have ey : y = v := by
          rcases sq_eq_sq_iff_eq_or_eq_neg.mp (hp.trans hq.symm) with h | h
          · exact h
          · exfalso; apply hn; linarith
        subst v
        dsimp only
        rw [show ∀ m : ℚ, m^2 - 2*x = m^2-x-x by intro m; ring]
        apply line
        have hy : y ≠ 0 := by intro h; apply hn; rw [h, zero_add]
        linear_combination div_mul_cancel₀ (3*x^2+A) (show 2*y ≠ 0 by exact mul_ne_zero (by norm_num) hy)
    · rename_i ne
      apply line
      have h := sub_ne_zero.mpr (Ne.symm ne)
      let m := (v-y)/(u-x)
      have e : m*(u-x) = v-y := div_mul_cancel₀ _ h
      change m^2 * (u-x) + 2*m*y = _
      apply mul_right_cancel₀ h
      linear_combination (m*(u-x)+v+y)*e + hq - hp
  have piC (A B : ℚ) (R : Option (ℚ × ℚ)) :
      OnParshin A B R → OnEC A B (parshinPi R) := by
    rcases R with _ | ⟨x,z⟩
    · exact id
    · simp [OnParshin, parshinPi, OnEC, ← pow_mul]
  refine ⟨?_, bez, ?_, add, piC, ?_, ?_, ⟨?_, ?_, ?_, ?_⟩, ?_, ?_⟩
  · intro A B x
    unfold omega2 phi2
    ring
  · intro A B x z hd h h' hz
    have ez : z = 0 := by simpa using hz
    apply hd
    rw [weierstrassDisc, ← bez A B x, ← h, ez, h']
    norm_num
  · intro A B x h R
    rcases R with _ | ⟨u,v⟩
    · simp [parshinPi]
    · simp [OnParshin, parshinPi]
      grind
  · intro A B x z hz h
    constructor
    · simp only [ne_eq, Option.some.injEq, Prod.mk.injEq]
      rintro ⟨_, e⟩
      apply hz; linarith
    · rintro (_ | ⟨u,v⟩)
      · simp [parshinPi]
      · simp [OnParshin, parshinPi, sq_eq_sq_iff_eq_or_eq_neg]
        grind
  · norm_num [weierstrassDisc]
  · rintro (_ | ⟨x,y⟩) h
    · simp [ecDouble, ecAdd]
    · simp only [OnEC] at h
      by_cases hy : y+y = 0
      · have ey : y = 0 := by linarith
        have e : x*(x-5)*(x+5) = 0 := by rw [ey] at h; linarith
        simp only [mul_eq_zero] at e
        simp [ecDouble, ecAdd, ey]
        rcases e with (h | h) | h <;> grind
      · have ey : y ≠ 0 := by intro e; apply hy; simp [e]
        simp [ecDouble, ecAdd, hy, ey]
  · norm_num [ecAdd]
  · norm_num [ecAdd]
  · have hb : OnEC (-25) 0 baseQ0 := by norm_num [OnEC, baseQ0]
    refine ⟨hb, ?_, ?_, ?_, ?_⟩
    · norm_num [targetP0, OnEC]
    · norm_num [targetP0, baseQ0, ecDouble, ecAdd]
    · intro R hr
      have t := add _ _ _ _ (piC _ _ _ hr) hb
      exact add _ _ _ _ t t
    · norm_num [OnParshin, parshinCover, parshinPi, ecDouble, ecAdd, baseQ0, targetP0]
  · intro g
    omega
