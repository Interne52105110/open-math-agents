import OMAStatements.S_mo_229415
import Mathlib

/-!
Induct on the upper bound. Compare the previous measurable maximum with the new term on a measurable set.
-/

open OMA.S_mo_229415 in
theorem OMA.solution : type_of% @OMA.S_mo_229415.main := by
  intro c M hM
  have hm (i : ℕ) : Measurable (fun x => ‖fourierPartialSum c i x‖) := by
    apply Continuous.measurable
    unfold fourierPartialSum
    fun_prop
  suffices ∀ F : ℕ → ℝ → ℝ, (∀ i, Measurable (F i)) →
      ∃ n : ℝ → ℕ, Measurable n ∧ ∀ x, 1 ≤ n x ∧ n x ≤ M ∧
        ∀ N, 1 ≤ N → N ≤ M → F N x ≤ F (n x) x from
    this (fun i x => ‖fourierPartialSum c i x‖) hm
  clear hm
  intro F hm
  induction M, hM using Nat.le_induction with
  | base =>
    refine ⟨fun _ => 1, measurable_const, fun x => ⟨le_rfl, le_rfl, ?_⟩⟩
    intro N h k
    have e := le_antisymm k h
    subst N
    exact le_rfl
  | succ m _ ih =>
    obtain ⟨n, hn, H⟩ := ih
    let s := {x | F (n x) x ≤ F (m+1) x}
    classical
    have hp : Measurable (fun p : ℝ × ℕ => F p.2 p.1) :=
      measurable_from_prod_countable_left hm
    have hn' : Measurable (fun x => F (n x) x) :=
      hp.comp (show Measurable (fun x => (x,n x)) from measurable_id.prodMk hn)
    have hs : MeasurableSet s := measurableSet_le hn' (hm (m+1))
    refine ⟨s.piecewise (fun _ => m+1) n, measurable_const.piecewise hs hn, ?_⟩
    intro x
    obtain ⟨a,b,d⟩ := H x
    by_cases hx : x ∈ s
    · simp only [Set.piecewise, if_pos hx]
      refine ⟨by omega, le_rfl, fun N h k => ?_⟩
      rcases k.eq_or_lt with rfl | l
      · exact le_rfl
      exact (d N h (by omega)).trans hx
    · simp only [Set.piecewise, if_neg hx]
      refine ⟨a, by omega, fun N h k => ?_⟩
      rcases k.eq_or_lt with rfl | l
      · exact le_of_not_ge (show ¬ F (n x) x ≤ F (m+1) x from hx)
      exact d N h (by omega)
