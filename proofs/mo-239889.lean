import OMAStatements.S_mo_239889
import Mathlib

/-!
Every path starts at its base point a, so for dist a b < ε the commute time is zero
and the hitting event has full probability, for b as well as for a. Hence d a b = d a a
when dist a b < ε, for both proposals, which gives both claims.
-/

open MeasureTheory in
open OMA.S_mo_239889 in
theorem OMA.solution : type_of% @OMA.S_mo_239889.main := by
  intro P _ hP ε hε T hT g h f D Q d hd
  have c0 : ∀ (a b' : ℝ) (w : PathR), w 0 = a → dist a b' < ε → commute ε a b' w = 0 := by
    intro a b' w hw hb
    have hm : w 0 ∈ Metric.ball b' ε := by rw [hw]; exact Metric.mem_ball.mpr hb
    unfold commute
    have hz : ((0 : NNReal) : ENNReal) ∈ {u : ENNReal | ∃ (s t : NNReal), s ≤ t ∧
        w s ∈ Metric.ball b' ε ∧ w t = a ∧ u = (t : ENNReal)} := ⟨0, 0, le_rfl, hm, hw, rfl⟩
    exact nonpos_iff_eq_zero.mp ((sInf_le hz).trans_eq ENNReal.coe_zero)
  have m0 : ∀ (a b' : ℝ) (w : PathR), w 0 = a → dist a b' < ε → w ∈ hit ε b' T :=
    fun a b' w hw hb => ⟨0, hT, by rw [hw]; exact Metric.mem_ball.mpr hb⟩
  have key : ∀ a b, dist a b < ε → d a b = d a a := by
    intro a b hab
    have haa : dist a a < ε := by rw [dist_self]; exact hε
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hd
    rcases hd with rfl | rfl
    · have hK : ∫⁻ w, commute ε a b w ∂P a = ∫⁻ w, commute ε a a w ∂P a :=
        lintegral_congr_ae ((hP a).mono fun w hw => by rw [c0 a b w hw hab, c0 a a w hw haa])
      show g ε * h (∫⁻ w, commute ε a b w ∂P a) = g ε * h (∫⁻ w, commute ε a a w ∂P a)
      rw [hK]
    · have hS : P a (hit ε b T) = P a (hit ε a T) :=
        measure_congr ((hP a).mono fun w hw =>
          propext ⟨fun _ => m0 a a w hw haa, fun _ => m0 a b w hw hab⟩)
      show f (P a (hit ε b T)) = f (P a (hit ε a T))
      rw [hS]
  refine ⟨fun hiff => ?_, fun h0 a b _ hab => (key a b hab).trans (h0 a)⟩
  have h1 : dist (0 : ℝ) (ε / 2) < ε := by
    rw [Real.dist_eq, abs_lt]
    constructor <;> linarith
  have h2 := (hiff 0 (ε / 2)).mp ((key 0 (ε / 2) h1).trans ((hiff 0 0).mpr rfl))
  linarith
