import OMAStatements.S_mo_304781
import Mathlib

/-!
Clear denominators to compare mutations. Transfer involutivity through that
comparison, and use the square of each coordinate difference for positivity.
-/

open OMA.S_mo_304781 in
theorem OMA.solution : type_of% @OMA.S_mo_304781.main := by
  have compat : ∀ {F : Type} [Field F] (L : LambdaTriple F),
      L.a ≠ 0 → L.b ≠ 0 → L.c ≠ 0 → L.b * L.b + L.c * L.c ≠ 0 →
      L.a * L.a + L.b * L.b + L.c * L.c ≠ 0 →
      lambdaToTrace (mutateA1 L) = mutateT1 (lambdaToTrace L) := by
    intro F _ L ha hb hc hd hs
    simp only [lambdaToTrace, mutateA1, mutateT1, TraceTriple.mk.injEq]
    constructor
    · field_simp
      ring
    constructor
    · rw [div_eq_div_iff (mul_ne_zero hc (div_ne_zero hd ha)) (mul_ne_zero hc ha)]
      field_simp
      ring
    · rw [div_eq_div_iff (mul_ne_zero (div_ne_zero hd ha) hb) (mul_ne_zero ha hb)]
      field_simp
      ring
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro F _ L ha hb hc
    simp only [frickePoly, lambdaToTrace]
    field_simp
    ring
  · intro L ha hb hc
    simp only [lambdaToTrace]
    refine ⟨(lt_div_iff₀ (mul_pos hb hc)).mpr ?_, (lt_div_iff₀ (mul_pos hc ha)).mpr ?_,
      (lt_div_iff₀ (mul_pos ha hb)).mpr ?_⟩
    · nlinarith [sq_nonneg (L.b - L.c)]
    · nlinarith [sq_nonneg (L.c - L.a)]
    · nlinarith [sq_nonneg (L.a - L.b)]
  · intro F _ L ha hb hc hd hs
    have hm := compat L ha hb hc hd hs
    have hinv : mutateA1 (mutateA1 L) = L := by
      cases L
      simp only [mutateA1, LambdaTriple.mk.injEq, and_true]
      dsimp only at ha hd
      rw [div_div_eq_mul_div, mul_comm, mul_div_cancel_right₀ _ hd]
    refine ⟨hm, ?_, ?_, hinv, ?_⟩
    · rw [← hm]
      simp only [lambdaToTrace, mutateA1]
      field_simp
      ring
    · rw [← hm]
      simp only [lambdaToTrace, mutateA1]
      field_simp
      ring
    · have h' : (mutateA1 L).a * (mutateA1 L).a + L.b * L.b + L.c * L.c ≠ 0 := by
        have hprod := mul_ne_zero hd hs
        have he : (mutateA1 L).a * (mutateA1 L).a + L.b * L.b + L.c * L.c =
            (L.b * L.b + L.c * L.c) * (L.a * L.a + L.b * L.b + L.c * L.c) / (L.a * L.a) := by
          simp only [mutateA1]
          field_simp
          ring
        rw [he]
        exact div_ne_zero hprod (mul_ne_zero ha ha)
      rw [← hm, ← compat (mutateA1 L) (div_ne_zero hd ha) hb hc hd h', hinv]
  · intro F _ L ha hb hc
    simp only [lambdaToTrace, shearFromLambda]
    refine ⟨?_, ?_, ?_, ?_⟩ <;> field_simp <;> ring
  · intro F _ T h
    unfold frickePoly at h
    constructor
    · simp only [frickePoly, dehnTwist1]
      linear_combination h
    · intro hy
      simp only [dehnTwist1, TraceTriple.mk.injEq, true_and]
      rw [eq_div_iff hy]
      linear_combination -h
  · intro F _ L ha hb hd
    simp only [mutateA1, mutateA2]
    rw [div_mul_eq_mul_div, div_eq_iff (div_ne_zero hd ha)]
    field_simp
    ring
