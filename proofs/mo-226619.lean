import OMAStatements.S_mo_226619
import Mathlib

/-!
Expand the cycle Laplacian and reindex the backward difference.
Zero energy forces equality along every edge, hence a constant vector.
-/

open OMA.S_mo_226619 in
theorem OMA.solution : type_of% @OMA.S_mo_226619.main := by
  intro n hn
  have ht : (2 : ZMod (n+1)) ≠ 0 := by
    have h := ZMod.val_natCast_of_lt (n := n+1) (a := 2) (by omega)
    norm_num at h
    intro he
    simp [he] at h
  have ho : (1 : ZMod (n+1)) ≠ 0 := fun h => ht (by rw [one_add_one_eq_two.symm, h, add_zero])
  have row (i j : ZMod (n+1)) :
      affineCartanA n i j = (if i = j then 2 else 0) -
        (if i + 1 = j then 1 else 0) - (if i - 1 = j then 1 else 0) := by
    have a : i + 1 ≠ i := fun h => ho (add_left_cancel (h.trans (add_zero i).symm))
    have b : i - 1 ≠ i := by simpa using ho
    have c : i + 1 ≠ i - 1 := by
      intro h
      have e := (eq_sub_iff_add_eq.mp h)
      rw [add_assoc, one_add_one_eq_two] at e
      exact ht (add_left_cancel (e.trans (add_zero i).symm))
    unfold affineCartanA
    split_ifs <;> grind
  have mv (v : ZMod (n+1) → ℝ) (i) :
      (Matrix.mulVec (affineCartanA n) v) i = 2 * v i - v (i+1) - v (i-1) := by
    simp [Matrix.mulVec, dotProduct, row, sub_mul, Finset.sum_sub_distrib, ite_mul]
  have energy (v : ZMod (n+1) → ℝ) :
      dotProduct v (Matrix.mulVec (affineCartanA n) v) = ∑ i, (v i - v (i+1))^2 := by
    let f := fun i : ZMod (n+1) => v i * (v i - v (i-1))
    calc
      _ = ∑ i, (v i * (v i - v (i+1)) + f i) := by
        apply Finset.sum_congr rfl
        intro i _
        dsimp [f]
        rw [mv]
        ring
      _ = ∑ i, (v i * (v i - v (i+1)) + f (i+1)) := by
        rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
        exact congrArg (_ + ·) (Equiv.sum_comp (Equiv.addRight (1 : ZMod (n+1))) f).symm
      _ = _ := by
        apply Finset.sum_congr rfl
        intro i _
        simp only [f, add_sub_cancel_right]
        ring
  have ker : LinearMap.ker (Matrix.toLin' (affineCartanA n)) =
      Submodule.span ℝ ({fun _ => (1 : ℝ)} : Set (ZMod (n+1) → ℝ)) := by
    ext v
    rw [LinearMap.mem_ker, Matrix.toLin'_apply, Submodule.mem_span_singleton]
    constructor
    · intro h
      have hz := (energy v).symm
      rw [h, dotProduct_zero] at hz
      have step (i : ZMod (n+1)) : v (i+1) = v i := by
        have e := (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => sq_nonneg _)).mp hz i
          (Finset.mem_univ _)
        nlinarith
      have hc (k : ℕ) : v (k : ZMod (n+1)) = v 0 := by
        induction k with
        | zero => rw [Nat.cast_zero]
        | succ k ih => rw [Nat.cast_succ, step, ih]
      refine ⟨v 0, ?_⟩
      funext i
      simpa using (hc i.val).symm
    · rintro ⟨c, rfl⟩
      funext i
      rw [mv]
      simp [two_mul]
  refine ⟨?_, fun v => (energy v).symm ▸ Finset.sum_nonneg (fun _ _ => sq_nonneg _), ker, ?_⟩
  · ext i j
    rw [Matrix.transpose_apply]
    have a : i = j + 1 ↔ j = i - 1 := by rw [eq_sub_iff_add_eq, eq_comm]
    have b : i = j - 1 ↔ j = i + 1 := by rw [eq_sub_iff_add_eq, eq_comm]
    unfold affineCartanA
    split_ifs <;> grind
  · rw [ker]
    apply finrank_span_singleton
    intro h
    exact one_ne_zero (show (1 : ℝ) = 0 from congrFun h 0)
