import OMAStatements.S_mo_430042
import Mathlib

/-!
Apply negative definiteness to the negative part, using the off-diagonal signs.
Compare discrepancies on a common model. The explicit two-dimensional form is a negative sum of squares.
-/

open OMA.S_mo_430042 in
theorem OMA.solution : type_of% @OMA.S_mo_430042.main := by
  have sum : ∀ {r : ℕ} (f : Fin r → ℤ), finSum f = ∑ i, f i := by
    intro r
    induction r with
    | zero => intro f; simp [finSum]
    | succ r ih =>
      intro f
      rw [finSum, ih, Fin.sum_univ_castSucc]
      rfl
  have inv (B : BirationalSystem) {Y Z W : B.Model} (q : B.Mor Z Y)
      (p : B.Mor W Z) (d : B.Divs Y) (F : B.Val) (h : B.IsDivisorOn F Z) :
      discrepVia B (B.compMor q p) d F = discrepVia B q d F := by
    have e := B.ramif_zero_on_strict p F h
    unfold abSub at e
    rw [B.coeff_pb_on_strict p F _ h] at e
    have eq : B.coeff F (B.K W) = B.coeff F (B.K Z) := by
      have u := congrArg (fun x => B.Coeff.add x (B.coeff F (B.K Z))) e
      rw [B.Coeff.add_assoc, B.Coeff.add_left_neg, B.Coeff.add_comm,
        B.Coeff.zero_add, B.Coeff.zero_add] at u
      exact u
    unfold discrepVia
    rw [eq, B.pb_comp, B.coeff_pb_on_strict p F _ h]
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro r E v
    constructor
    · intro h
      let w := fun i => min (v i) 0
      have hw : 0 ≤ bilinForm E.M w w := by
        rw [bilinForm, sum]
        apply Finset.sum_nonneg
        intro i _
        by_cases hi : 0 ≤ v i
        · simp [w, min_eq_right hi]
        apply mul_nonneg_of_nonpos_of_nonpos (min_le_right _ _)
        apply le_trans _ (h i)
        rw [matVec, matVec, sum, sum]
        apply Finset.sum_le_sum
        intro j _
        by_cases e : i = j
        · subst j
          simp [w, min_eq_left (le_of_not_ge hi)]
        exact mul_le_mul_of_nonneg_left (min_le_left _ _) (E.off_diag_nonneg i j e)
      intro i
      exact (E.neg_def w (le_antisymm (E.neg_semidef w) hw) i) ▸
        (show w i ≤ v i from min_le_left _ _)
    · intro h
      apply E.neg_def
      rw [bilinForm, sum]
      simp [h]
  · intro B Y W Z q t d F h k
    obtain ⟨V, p, s, e⟩ := B.commonDom q t
    rw [← inv B q p d F h, ← inv B t s d F k, e]
  · intro B X Y Z f g d c F he h
    obtain ⟨W, p, q, e⟩ := B.commonDom g f
    refine ⟨W, p, q, e, B.lift_divisor p F h, ?_, inv B g p c F h⟩
    unfold discrepVia
    rw [he, e, B.pb_comp]
  · have form (v : Fin 2 → ℤ) :
        bilinForm matW v v = -(v 0 ^ 2 + (v 0 - v 1) ^ 2) := by
      simp [bilinForm, matVec, sum, Fin.sum_univ_two, matW]
      ring
    let E : ExceptionalIntersection 2 := {
      M := matW
      symm := by decide
      off_diag_nonneg := by decide
      neg_semidef := by
        intro v
        rw [form]
        exact neg_nonpos.mpr (by positivity)
      neg_def := by
        intro v h i
        rw [form] at h
        have h0 : v 0 = 0 := by nlinarith [sq_nonneg (v 0 - v 1)]
        fin_cases i
        · exact h0
        · change v 1 = 0
          nlinarith }
    refine ⟨?_, ?_, ?_, ?_, ⟨E, rfl⟩, by decide, by decide, by decide, by decide⟩
    · intro h
      exact (by decide : (1, 1) ∉ fanZ) (h _ (by decide))
    · intro h
      exact (by decide : (1, 2) ∉ fanY) (h _ (by decide))
    · intro r hr
      simp [fanY] at hr
      rcases hr with rfl | rfl | rfl <;> decide
    · intro r hr
      simp [fanZ] at hr
      rcases hr with rfl | rfl | rfl <;> decide
