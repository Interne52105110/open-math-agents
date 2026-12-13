import OMAStatements.S_mo_359689
import Mathlib

/-!
Polynomial units over a field are constant. Multiply around the cycle
and cancel the nonzero initial value. Conversely choose successive tail products.
-/

open Polynomial in
theorem OMA.solution : type_of% @OMA.S_mo_359689.main := by
  have cycle (k : Type) [Field k] (c : Fin 4 → kˣ) (u : Fin 4 → (Polynomial k)ˣ)
      (h : ∀ i : Fin 4, (u i).val.eval 1 = (c i : k) * (u (i + 1)).val.eval 0) :
      c 0 * c 1 * c 2 * c 3 = 1 := by
    have e (i : Fin 4) : (u i).val.eval 0 = (c i : k) * (u (i + 1)).val.eval 0 := by
      obtain ⟨r, _, hr⟩ := Polynomial.isUnit_iff.mp (u i).isUnit
      exact (show (u i).val.eval 0 = (u i).val.eval 1 by rw [← hr, eval_C, eval_C]).trans (h i)
    have hn : (u 0).val.eval 0 ≠ 0 := ((u 0).isUnit.map (evalRingHom 0)).ne_zero
    apply Units.ext
    apply mul_right_cancel₀ hn
    simp only [Units.val_mul, Units.val_one, one_mul, mul_assoc]
    exact ((e 0).trans (congrArg ((c 0 : k) * ·) ((e 1).trans
      (congrArg ((c 1 : k) * ·) ((e 2).trans (congrArg ((c 2 : k) * ·) (e 3))))))).symm
  constructor
  · intro k _ c
    constructor
    · rintro ⟨u, h₀, h₁, h₂, h₃⟩
      apply cycle k c u
      intro i
      fin_cases i
      · exact h₀
      · exact h₁
      · exact h₂
      · exact h₃
    · intro h
      let v : Fin 4 → kˣ := ![1, c 1 * c 2 * c 3, c 2 * c 3, c 3]
      refine ⟨fun i => Units.map C.toMonoidHom (v i), ?_⟩
      have e := congrArg Units.val h
      simp only [Units.val_mul, Units.val_one, mul_assoc] at e
      simp [v, mul_assoc, e]
  · let c : Fin 4 → ℚˣ := ![-1, 1, 1, 1]
    refine ⟨c, ?_⟩
    rintro ⟨u, h₀, h₁, h₂, h₃⟩
    have he := cycle ℚ c u (by
      intro i
      fin_cases i
      · exact h₀
      · exact h₁
      · exact h₂
      · exact h₃)
    have hf := congrArg Units.val he
    change (-1 : ℚ) * 1 * 1 * 1 = 1 at hf
    norm_num at hf
