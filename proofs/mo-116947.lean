import OMAStatements.S_mo_116947
import Mathlib

/-!
Mass and moment are additive. A nonempty support gives positive mass,
so compression preserves the moment by cancellation in that case.
For empty support the moment vanishes directly.
-/

open OMA.S_mo_116947 in
theorem OMA.solution : type_of% @OMA.S_mo_116947.main := by
  have ma (D E : ℝ →₀ ℕ) : massOf (D + E) = massOf D + massOf E := by
    exact Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl)
  have mo (D E : ℝ →₀ ℕ) : momentOf (D + E) = momentOf D + momentOf E := by
    unfold momentOf
    exact Finsupp.sum_add_index' (by simp) (by simp [add_mul])
  have mc (D : ℝ →₀ ℕ) : massOf (compress D) = massOf D := by
    simp [compress, massOf]
  have oc (D : ℝ →₀ ℕ) : momentOf (compress D) = momentOf D := by
    unfold compress momentOf
    rw [Finsupp.sum_single_index (by simp)]
    by_cases h : D.support.Nonempty
    · have hp : 0 < massOf D :=
        Finset.sum_pos (fun i hi => Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hi)) h
      exact mul_inv_cancel_left₀ (Nat.cast_ne_zero.mpr hp.ne') (momentOf D)
    · have he := Finset.not_nonempty_iff_eq_empty.mp h
      simp [massOf, Finsupp.sum, he]
  refine ⟨mc, ?_, ?_⟩
  · intro D E
    unfold compress
    change Finsupp.single (center (D + E)) (massOf (D + E)) =
      Finsupp.single (center (compress D + compress E)) (massOf (compress D + compress E))
    simp only [center, ma, mo, mc, oc]
  · intro p q
    unfold compress center
    rw [ma, mo]
    norm_num [massOf, momentOf]
    congr 1
    ring
