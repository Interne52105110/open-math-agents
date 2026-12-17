import OMAStatements.S_mo_228842
import Mathlib

/-!
Restrict both tangential derivatives to the coordinate sheet. The two
tangential summands give the intrinsic formula, leaving a sum of squares.
-/

open OMA.S_mo_228842 Finset in
theorem OMA.solution : type_of% @OMA.S_mo_228842.main := by
  intro n g w a b s t _ _ _ hs _ _ _ hg hzero
  let K := -deriv (deriv w) s / (2 * w s) + (deriv w s)^2 / (4 * (w s)^2)
  have calcK (m : ℕ) (f : MetricCoeffs m)
      (hf : ∀ i j u v, f i j (sheet u v) = if i = j then diagonal (w u) i else 0)
      (hz : ∀ k : Fin m, christoffel f (sheet s t) alongS alongS (.inr k) = 0) :
      sectional f (sheet s t) (w s) = K + mixedNormSq f (sheet s t) / w s := by
    have ds (F : Coord m → ℝ) (u v : ℝ) :
        coordDeriv alongS F (sheet u v) = deriv (fun z => F (sheet z v)) u := by
      have e (r : ℝ) : sheet (n := m) u v + r • axis alongS = sheet (u + r) v := by
        simp only [sheet, add_smul, add_right_comm]
      unfold coordDeriv
      simp_rw [e]
      simpa only [add_zero] using deriv_comp_const_add (fun z => F (sheet z v)) u 0
    have dt (F : Coord m → ℝ) (u v : ℝ) :
        coordDeriv alongT F (sheet u v) = deriv (fun z => F (sheet u z)) v := by
      have e (r : ℝ) : sheet (n := m) u v + r • axis alongT = sheet u (v + r) := by
        simp only [sheet, add_smul, add_assoc]
      unfold coordDeriv
      simp_rw [e]
      simpa only [add_zero] using deriv_comp_const_add (fun z => F (sheet u z)) v 0
    unfold sectional mixedNormSq
    rw [Fintype.sum_sum_type, Fintype.sum_bool]
    simp only [hz, zero_mul, sub_zero]
    simp only [show (Sum.inl false : Index m) = alongS from rfl,
      show (Sum.inl true : Index m) = alongT from rfl]
    simp only [christoffel, ds, dt, hf]
    simp [diagonal, alongS, alongT, K]
    field_simp
    ring
  have hi : gaussian w s t = K := by
    unfold gaussian
    rw [calcK 0 (intrinsic w) (by
      intro i j u v
      simp [intrinsic, sheet, axis, alongS, alongT]) (fun k => Fin.elim0 k)]
    simp [mixedNormSq]
  rw [hi, calcK n g hg (fun k => hzero (.inr k))]
  exact ⟨rfl, (add_sub_cancel_right _ _).symm, le_add_of_nonneg_right
    (div_nonneg (sum_nonneg fun _ _ => sq_nonneg _) hs.le)⟩
