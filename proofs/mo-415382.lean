import OMAStatements.S_mo_415382
import Mathlib

/-!
Write each form as a sum of squares along edges, weighted by the positive null vector.
A zero coordinate forces all coordinates of a null vector to vanish.
-/

open OMA.S_mo_415382 in
theorem OMA.solution : type_of% @OMA.S_mo_415382.main := by
  have bound : ∀ {n : ℕ} (T : Fin (n+1) → Bool), IsProperSubset T → subsetCard T ≤ n := by
    rintro n T ⟨i,hi⟩
    have h : (List.finRange (n+1)).countP T < (List.finRange (n+1)).length :=
      List.countP_lt_length_iff.mpr ⟨i, List.mem_finRange i, hi⟩
    rw [List.length_finRange] at h
    exact Nat.le_of_lt_succ h
  constructor
  · have eqv : ∀ T : Fin 7 → Bool, IsSpherical cartanE6Aff T ↔ IsProperSubset T := by
      intro T
      constructor
      · intro h
        by_contra hn
        have bad := h ![3,2,1,2,1,2,1] (fun i hi => (hn ⟨i,hi⟩).elim) ⟨0,by decide⟩
        exact (by decide : ¬ 0 < cartanE6Aff ![3,2,1,2,1,2,1]) bad
      · rintro ⟨i,hi⟩ x hx ⟨j,hj⟩
        have hz := hx i hi
        by_contra! h
        have form : 12 * cartanE6Aff x =
          2 * (3 * x 1 - 2 * x 0) ^ 2 +
          6 * (2 * x 2 - 1 * x 1) ^ 2 +
          2 * (3 * x 3 - 2 * x 0) ^ 2 +
          6 * (2 * x 4 - 1 * x 3) ^ 2 +
          2 * (3 * x 5 - 2 * x 0) ^ 2 +
          6 * (2 * x 6 - 1 * x 5) ^ 2 := by
          unfold cartanE6Aff
          ring
        have p0 := sq_nonneg (3 * x 1 - 2 * x 0)
        have p1 := sq_nonneg (2 * x 2 - 1 * x 1)
        have p2 := sq_nonneg (3 * x 3 - 2 * x 0)
        have p3 := sq_nonneg (2 * x 4 - 1 * x 3)
        have p4 := sq_nonneg (3 * x 5 - 2 * x 0)
        have p5 := sq_nonneg (2 * x 6 - 1 * x 5)
        have e0 : (3 * x 1 - 2 * x 0) = 0 := sq_eq_zero_iff.mp (by omega)
        have e1 : (2 * x 2 - 1 * x 1) = 0 := sq_eq_zero_iff.mp (by omega)
        have e2 : (3 * x 3 - 2 * x 0) = 0 := sq_eq_zero_iff.mp (by omega)
        have e3 : (2 * x 4 - 1 * x 3) = 0 := sq_eq_zero_iff.mp (by omega)
        have e4 : (3 * x 5 - 2 * x 0) = 0 := sq_eq_zero_iff.mp (by omega)
        have e5 : (2 * x 6 - 1 * x 5) = 0 := sq_eq_zero_iff.mp (by omega)
        have allzero : x 0 = 0 := by fin_cases i <;> dsimp at hz <;> omega
        fin_cases j <;> dsimp at hj <;> omega
    refine ⟨eqv, fun T h => bound T ((eqv T).mp h), ?_, by decide, by decide, by decide⟩
    exact ⟨fun i => i != 0, (eqv _).mpr ⟨0, rfl⟩, by decide⟩
  · have eqv : ∀ T : Fin 8 → Bool, IsSpherical cartanE7Aff T ↔ IsProperSubset T := by
      intro T
      constructor
      · intro h
        by_contra hn
        have bad := h ![4,3,2,1,3,2,1,2] (fun i hi => (hn ⟨i,hi⟩).elim) ⟨0,by decide⟩
        exact (by decide : ¬ 0 < cartanE7Aff ![4,3,2,1,3,2,1,2]) bad
      · rintro ⟨i,hi⟩ x hx ⟨j,hj⟩
        have hz := hx i hi
        by_contra! h
        have form : 24 * cartanE7Aff x =
          2 * (4 * x 1 - 3 * x 0) ^ 2 +
          4 * (3 * x 2 - 2 * x 1) ^ 2 +
          12 * (2 * x 3 - 1 * x 2) ^ 2 +
          2 * (4 * x 4 - 3 * x 0) ^ 2 +
          4 * (3 * x 5 - 2 * x 4) ^ 2 +
          12 * (2 * x 6 - 1 * x 5) ^ 2 +
          3 * (4 * x 7 - 2 * x 0) ^ 2 := by
          unfold cartanE7Aff
          ring
        have p0 := sq_nonneg (4 * x 1 - 3 * x 0)
        have p1 := sq_nonneg (3 * x 2 - 2 * x 1)
        have p2 := sq_nonneg (2 * x 3 - 1 * x 2)
        have p3 := sq_nonneg (4 * x 4 - 3 * x 0)
        have p4 := sq_nonneg (3 * x 5 - 2 * x 4)
        have p5 := sq_nonneg (2 * x 6 - 1 * x 5)
        have p6 := sq_nonneg (4 * x 7 - 2 * x 0)
        have e0 : (4 * x 1 - 3 * x 0) = 0 := sq_eq_zero_iff.mp (by omega)
        have e1 : (3 * x 2 - 2 * x 1) = 0 := sq_eq_zero_iff.mp (by omega)
        have e2 : (2 * x 3 - 1 * x 2) = 0 := sq_eq_zero_iff.mp (by omega)
        have e3 : (4 * x 4 - 3 * x 0) = 0 := sq_eq_zero_iff.mp (by omega)
        have e4 : (3 * x 5 - 2 * x 4) = 0 := sq_eq_zero_iff.mp (by omega)
        have e5 : (2 * x 6 - 1 * x 5) = 0 := sq_eq_zero_iff.mp (by omega)
        have e6 : (4 * x 7 - 2 * x 0) = 0 := sq_eq_zero_iff.mp (by omega)
        have allzero : x 0 = 0 := by fin_cases i <;> dsimp at hz <;> omega
        fin_cases j <;> dsimp at hj <;> omega
    refine ⟨eqv, fun T h => bound T ((eqv T).mp h), ?_, by decide, by decide, by decide⟩
    exact ⟨fun i => i != 0, (eqv _).mpr ⟨0, rfl⟩, by decide⟩
