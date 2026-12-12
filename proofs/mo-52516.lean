import OMAStatements.S_mo_52516
import Mathlib

/-!
The logarithm supplies surjectivity and the periods give the kernel. A section would lift minus one to additive two-torsion.
-/

theorem OMA.solution : type_of% @OMA.S_mo_52516.main := by
  let c : ℂ := 2 * Real.pi * Complex.I
  have hc : c ≠ 0 := by
    unfold c
    exact mul_ne_zero (mul_ne_zero (by norm_num)
      (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) Complex.I_ne_zero
  let i : ℤ →+ ℂ :=
    { toFun := fun k => k * c
      map_zero' := by simp
      map_add' := by intros; rw [Int.cast_add, add_mul] }
  let p : Multiplicative ℂ →* ℂˣ :=
    { toFun := fun z => Units.mk0 (Complex.exp z.toAdd) (Complex.exp_ne_zero _)
      map_one' := Units.ext Complex.exp_zero
      map_mul' := fun x y => Units.ext (Complex.exp_add x.toAdd y.toAdd) }
  refine ⟨i, p, ?_, fun _ => rfl, ?_, ?_, ?_, ?_⟩
  · intro k
    change (k : ℂ) * (2 * Real.pi * Complex.I) = _
    ring
  · intro a b h
    exact_mod_cast (mul_right_cancel₀ hc (show (a : ℂ) * c = b * c from h))
  · intro u
    exact ⟨Multiplicative.ofAdd (Complex.log u), Units.ext (Complex.exp_log u.ne_zero)⟩
  · intro z
    rw [Units.ext_iff]
    change Complex.exp z = 1 ↔ ∃ k : ℤ, (k : ℂ) * c = z
    rw [Complex.exp_eq_one_iff]
    exact exists_congr fun _ => eq_comm
  · rintro ⟨s, hs⟩
    have h : s (-1) * s (-1) = 1 := by rw [← map_mul, neg_mul_neg, one_mul, map_one]
    have hz := congrArg Multiplicative.toAdd h
    change (s (-1)).toAdd + (s (-1)).toAdd = 0 at hz
    rw [← two_mul] at hz
    have he : s (-1) = 1 := congrArg Multiplicative.ofAdd
      ((mul_eq_zero.mp hz).resolve_left (by norm_num))
    have he' := hs (-1)
    rw [he, map_one] at he'
    have hn : (1 : ℂ) = -1 := congrArg Units.val he'
    norm_num at hn
