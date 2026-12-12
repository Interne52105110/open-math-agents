import OMAStatements.S_mo_506993
import Mathlib

/-!
Apply the discriminant bound to the quadratic form along a line.
The second assertion follows from cancellation of the eigenvalues and injectivity.
-/

theorem OMA.solution : type_of% @OMA.S_mo_506993.main := by
  constructor
  · intro H _ _ G L B C _ hG hL hs hp he
    let M := max 1 C
    have hm : 1 ≤ M := le_max_left _ _
    have hb (x : H) : B x x ≤ M * (G x + L x) := by
      nlinarith [he x, mul_le_mul_of_nonneg_right hm (hG x),
        mul_le_mul_of_nonneg_right (show C ≤ M from le_max_right _ _) (hL x)]
    refine ⟨hb, ?_⟩
    intro x y
    have h (t : ℝ) : 0 ≤ B x x * (t * t) + (2 * B x y) * t + B y y := by
      have hh := hp (t • x + y)
      simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply,
        smul_eq_mul, hs y x] at hh
      linarith
    have hsq : (B x y) ^ 2 ≤ B x x * B y y := by
      have hh := discrim_le_zero h
      unfold discrim at hh
      linarith
    have hx := add_nonneg (hG x) (hL x)
    have hy := add_nonneg (hG y) (hL y)
    have hm0 : 0 < M := by linarith
    change |B x y| ≤ M * Real.sqrt (G x + L x) * Real.sqrt (G y + L y)
    apply le_of_sq_le_sq _ (by positivity)
    rw [sq_abs, mul_pow, mul_pow, Real.sq_sqrt hx, Real.sq_sqrt hy]
    exact hsq.trans ((mul_le_mul (hb x) (hb y) (hp y) ((hp x).trans (hb x))).trans_eq
      (by ring))
  · intro U W Z _ _ _ _ _ _ A B T P ν u w ht ha hi hw hl
    constructor
    · intro k
      rw [ht, ha, hw k]
      simp
    · exact hl.map' (P u) (LinearMap.ker_eq_bot'.mpr hi)
