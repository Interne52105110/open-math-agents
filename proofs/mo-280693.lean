import OMAStatements.S_mo_280693
import Mathlib

/-!
Undo the shift and apply a positive twist to rule out negative effective
weights using the degree zero equivalence. Induct over rows and realize
the axioms by integer weights with minimum as direct sum.
-/

open OMA.S_mo_280693 in
theorem OMA.solution : type_of% @OMA.S_mo_280693.main := by
  have formula (C : Calculus) (d : ℕ) (Y : SmoothPiece C d) (n : ℤ) :
      Y.shriek n = C.shift (-2 * (d : ℤ)) (C.twist (n - d) Y.motive) := by
    rw [Y.projection n, Y.purity, C.commute, C.twist_add, sub_eq_add_neg]
  have pos (C : Calculus) (d : ℕ) (Y : SmoothPiece C d) (n : ℤ)
      (h : (d : ℤ) ≤ n) : C.eff (Y.shriek n) := by
    rw [formula]
    exact C.shift_eff _ _ (C.twist_eff _ _ (by omega) Y.effective)
  refine ⟨formula, ?_, ?_⟩
  · intro C rows n
    induction rows with
    | nil => simp [total, C.zero_eff]
    | cons r rs ih =>
      have bound (h : C.eff (r.whole.shriek n)) : (r.dim : ℤ) ≤ n := by
        by_contra! hlt
        rw [formula] at h
        have h' := C.shift_eff (-(-2 * (r.dim : ℤ))) _ h
        rw [C.shift_add, neg_add_cancel, C.shift_zero] at h'
        have hh := C.negative ((r.dim : ℤ) - n) _ (by omega) h'
        rw [C.twist_add, sub_add_sub_cancel, sub_self, C.twist_zero] at hh
        have e := r.degree_zero
        have he := hh.elim (e.symm 0) (e.symm 1)
        exact zero_ne_one (e.symm.injective he)
      simp only [total, C.sum_eff, List.forall_mem_cons]
      exact ⟨and_congr ⟨bound, pos C _ _ _⟩ ih.1,
        fun h => ⟨pos C _ _ _ (bound h.1), ih.2 h.2⟩⟩
  · let C : Calculus := {
      Obj := ℤ
      shift := fun _ x => x
      twist := fun m x => m + x
      zero := 0
      direct := min
      eff := fun x => 0 ≤ x
      H00 := fun x => if x = 0 then ℤ else Unit
      shift_zero := fun _ => rfl
      shift_add := fun _ _ _ => rfl
      twist_zero := zero_add
      twist_add := fun a b x => (add_assoc a b x).symm
      commute := fun _ _ _ => rfl
      zero_eff := le_rfl
      sum_eff := fun _ _ => le_min_iff
      shift_eff := fun _ _ h => h
      twist_eff := fun _ _ h g => add_nonneg h g
      negative := fun m x h g => by
        rw [if_neg (show m + x ≠ 0 by omega)]
        infer_instance }
    refine ⟨C, fun d => ?_⟩
    let Y : SmoothPiece C d := ⟨(0 : ℤ), fun n => n + (-(d : ℤ)), le_rfl,
      by change 0 + -(d : ℤ) = -↑d + 0; omega,
      fun n => by change n + -(d : ℤ) = n + (0 + -↑d); omega⟩
    exact ⟨⟨d,Y,Y,Equiv.refl ℤ⟩,rfl⟩
