import OMAStatements.S_mo_478013
import Mathlib

/-!
Differentiate the chords along each coordinate. Only one term survives in each
wedge. The shift in its numerator disappears by alternation of the determinant.
-/

open OMA.S_mo_478013 in
theorem OMA.solution : type_of% @OMA.S_mo_478013.main := by
  intro γ h
  have d (q : Parameters) (i j : Fin 4) :
      HasDerivAt (fun t => γ (Function.update q i t j))
        (if j = i then deriv γ (q j) else 0) (q i) := by
    by_cases e : j = i
    · subst j
      simp only [Function.update_self, ↓reduceIte]
      exact (h.1.differentiable (by simp) _).hasDerivAt
    · simp only [Function.update_of_ne e, if_neg e]
      exact hasDerivAt_const _ _
  have dc (q : Parameters) (j k i : Fin 4) :
      partialDeriv (chord γ j k) q i =
        (if j = i then deriv γ (q j) else 0) - (if k = i then deriv γ (q k) else 0) :=
    ((d q i j).sub (d q i k)).deriv
  have ds (q : Parameters) (j k l m i : Fin 4) :
      partialDeriv (shiftedChord γ j k l m) q i =
        partialDeriv (chord γ j k) q i +
        (q 3 • partialDeriv (chord γ l m) q i +
          (if (3 : Fin 4) = i then (1 : ℝ) else 0) • chord γ l m q) := by
    have dt : HasDerivAt (fun t => Function.update q i t 3)
        (if (3 : Fin 4) = i then (1 : ℝ) else 0) (q i) := by
      by_cases e : (3 : Fin 4) = i
      · subst i
        simp only [Function.update_self, ↓reduceIte]
        exact hasDerivAt_id' _
      · simp only [Function.update_of_ne e, if_neg e]
        exact hasDerivAt_const _ _
    rw [dc, dc]
    simpa only [Function.update_eq_self, Pi.sub_apply, chord] using!
      ((d q i j).sub (d q i k) |>.add (dt.smul ((d q i l).sub (d q i m)))).deriv
  have a (x u v : Space) : area x u v = kernel x u v := by
    unfold area kernel tripleProduct
    rw [Matrix.det_fin_three]
    simp
    ring
  have z (x v : Space) : area x 0 v = 0 := by simp [area]
  have z' (x v : Space) : area x v 0 = 0 := by simp [area]
  have n (x u v : Space) : area x u (-v) = -area x u v := by
    simp only [area, Pi.neg_apply]
    ring
  have n' (x u v : Space) : area x (-u) v = area x v u := by
    simp only [area, Pi.neg_apply]
    ring
  have nu (x u v : Space) : area x (-u) v = -area x u v := by
    simp only [area, Pi.neg_apply]
    ring
  have rev (x y u v : Space) : area (x - y) u v = area (y - x) v u := by
    rw [← neg_sub x y]
    simp only [area, radius, Pi.neg_apply, neg_sq]
    ring
  have sh (x y u : Space) (s : ℝ) :
      area (x + s • y) u y = tripleProduct x u y / radius (x + s • y) ^ 3 := by
    simp [area, tripleProduct, Matrix.det_fin_three]
    ring
  have e4 : wedgeCoeff (chord γ 0 2) (chord γ 3 1) = coordinates4 γ := by
    funext q
    simp only [wedgeCoeff, coeff, dc]
    simp [z, z', n, n', coordinates4, chord]
    rw [rev, a, a]
  have e1 : wedgeCoeff (chord γ 0 1) (shiftedChord γ 1 2 0 1) = coordinates31 γ := by
    funext q
    simp only [wedgeCoeff, coeff, ds, dc]
    simp [z, z', coordinates31, shiftedChord, chord]
    rw [n, neg_mul, nu, mul_neg, neg_neg, sh, a]
  have e2 : wedgeCoeff (chord γ 1 2) (shiftedChord γ 0 1 1 2) = coordinates32 γ := by
    funext q
    simp only [wedgeCoeff, coeff, ds, dc]
    simp [z, z', coordinates32, shiftedChord, chord]
    rw [n, ← nu, n', sh, a]
  have e3 : wedgeCoeff (chord γ 2 0) (shiftedChord γ 0 1 2 0) = coordinates33 γ := by
    funext q
    simp only [wedgeCoeff, coeff, ds, dc]
    simp [z, z', coordinates33, shiftedChord, chord]
    rw [n', nu, mul_neg, neg_neg, sh, a]
  unfold displayedIntegral
  rw [e4, e1, e2, e3]
