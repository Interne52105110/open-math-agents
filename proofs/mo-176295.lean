import OMAStatements.S_mo_176295
import Mathlib

/-!
Check the two Boolean labels directly.
The two evaluations diagonalize multiplication, and their sum and difference recover the inputs.
-/

open OMA.S_mo_176295 in
theorem OMA.solution : type_of% @OMA.S_mo_176295.main := by
  intro E K _ t inv free
  refine ⟨?_, fun a => ⟨(false,a), rfl⟩, ?_, ?_, ?_⟩
  · intro x a h
    exact free a (congrArg Prod.snd h)
  · rintro ⟨i,a⟩ ⟨j,b⟩
    cases i <;> cases j <;> simp [down, OMA.S_mo_176295.flip] <;> grind
  · exact ⟨(0,1), by simp, by simp [prodQuad]⟩
  intro s h₂ hs
  have hm : ∀ x y, sheets s (prodQuad (s*s) x y) =
        ((sheets s x).1 * (sheets s y).1, (sheets s x).2 * (sheets s y).2) := by
    intro x y
    simp only [sheets, prodQuad, Prod.mk.injEq]
    constructor <;> ring
  have inj : Function.Injective (sheets s) := by
    rintro ⟨a,b⟩ ⟨c,d⟩ h
    simp only [sheets, Prod.mk.injEq] at h ⊢
    grind
  refine ⟨hm, ?_, ?_⟩
  · rintro ⟨a,b⟩
    let x := ((a+b)/2, (a-b)/(2*s))
    have hx : sheets s x = (a,b) := by
      simp only [sheets, x, Prod.mk.injEq]
      constructor <;> field_simp <;> ring
    exact ⟨x, hx, fun y hy => inj (hy.trans hx.symm)⟩
  · intro x h
    have e := hm x x
    rw [h] at e
    apply inj
    have hz : sheets s (0,0) = (0,0) := by simp [sheets]
    rw [hz] at e ⊢
    exact Prod.ext (mul_self_eq_zero.mp (congrArg Prod.fst e.symm))
      (mul_self_eq_zero.mp (congrArg Prod.snd e.symm))
