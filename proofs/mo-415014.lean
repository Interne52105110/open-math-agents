import OMAStatements.S_mo_415014
import Mathlib

/-!
Take F a b u v = a*v - b*u and g = h = X. Each clause is a direct computation;
the cross-multiplication clause picks c = u/a (or v/b when a = 0), and the ideal
clause holds since x * t already lies in the span of x.
-/

theorem OMA.solution : type_of% @OMA.S_mo_415014.main := by
  refine ⟨fun a b u v => a*v - b*u, Polynomial.X, Polynomial.X, fun _ _ _ _ => rfl,
    ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro a b t
    simp only [Polynomial.eval_X]
    constructor <;> intro hh <;> linear_combination -hh
  · intro a b s
    simp only [Polynomial.eval_X]
    constructor <;> intro hh <;> linear_combination hh
  · intro a b
    show a*b - b*a = 0
    ring
  · intro a b u v hab huv hF
    change a*v - b*u = 0 at hF
    by_cases ha : a = 0
    · subst ha
      have hb : b ≠ 0 := hab.resolve_left (fun h => h rfl)
      have hbu : b * u = 0 := by linear_combination -hF
      have hu : u = 0 := (mul_eq_zero.mp hbu).resolve_left hb
      have hv : v ≠ 0 := huv.resolve_left (fun h => h hu)
      refine ⟨v / b, div_ne_zero hv hb, by rw [hu, mul_zero], ?_⟩
      rw [div_mul_cancel₀ v hb]
    · have hu : u ≠ 0 := by
        rintro rfl
        have hav : a * v = 0 := by linear_combination hF
        exact huv.elim (fun h => h rfl) (fun h => h ((mul_eq_zero.mp hav).resolve_left ha))
      refine ⟨u / a, div_ne_zero hu ha, by rw [div_mul_cancel₀ u ha], ?_⟩
      rw [div_mul_eq_mul_div, eq_div_iff ha]
      linear_combination hF
  · intro R x t p hp
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, or_self] at hp
    subst hp
    rw [Polynomial.aeval_X]
    apply le_antisymm
    · rw [Ideal.span_le]
      intro y hy
      rcases hy with rfl | rfl
      · exact Ideal.subset_span rfl
      · exact Ideal.mul_mem_right t _ (Ideal.subset_span rfl)
    · exact Ideal.span_mono (Set.singleton_subset_iff.mpr (Set.mem_insert _ _))
  · intro u v
    show 0*v - 0*u = 0
    ring
