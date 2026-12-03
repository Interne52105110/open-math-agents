import OMAStatements.S_mo_352597
import Mathlib

/-!
The set of walks with no m crossings is the disjoint finite union of the sign regions whose
sign pattern has no m crossings; the regions are measurable, so additivity of the measure
over a finite disjoint union gives the formula.
-/

open MeasureTheory OMA.S_mo_352597 in
theorem OMA.solution : type_of% @OMA.S_mo_352597.main := by
  intro n m
  classical
  have hsign : ∀ z : ℝ, (signAt z = 0 ↔ z < 0) ∧ (signAt z = 2 ↔ 0 < z) := by
    intro z
    rcases lt_trichotomy z 0 with h | h | h
    · simp [signAt, h, lt_asymm h]
    · subst h
      simp [signAt]
    · simp [signAt, h, lt_asymm h]
  have hset : noCrossings (n := n) m =
      ⋃ s ∈ Finset.univ.filter (fun s : Fin (n + 1) → Fin 3 => ¬ hasCrossings m s), region s := by
    ext x
    simp only [Set.mem_iUnion, exists_prop]
    constructor
    · intro hx
      change ¬ _ at hx
      refine ⟨fun j => signAt (walkValue x j), ?_, fun j => rfl⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rintro ⟨a, b, h1, h2⟩
      exact hx ⟨a, b, fun i => ⟨(h1 i).1, (hsign _).1.1 (h1 i).2.1, (hsign _).2.1 (h1 i).2.2⟩, h2⟩
    · rintro ⟨s, hs, hxs⟩
      have hxs' : ∀ j, signAt (walkValue x j) = s j := hxs
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hs
      change ¬ _
      rintro ⟨a, b, h1, h2⟩
      apply hs
      refine ⟨a, b, fun i => ⟨(h1 i).1, ?_, ?_⟩, h2⟩
      · rw [← hxs']
        exact (hsign _).1.2 (h1 i).2.1
      · rw [← hxs']
        exact (hsign _).2.2 (h1 i).2.2
  have hd : ∀ s t : Fin (n + 1) → Fin 3, s ≠ t → Disjoint (region (n := n) s) (region t) := by
    intro s t hst
    refine Set.disjoint_left.mpr fun x hx hy => hst (funext fun j => ?_)
    have hx' : ∀ j, signAt (walkValue x j) = s j := hx
    have hy' : ∀ j, signAt (walkValue x j) = t j := hy
    exact (hx' j).symm.trans (hy' j)
  have hwalk : ∀ j : Fin (n + 1), Measurable fun x : Fin n → ℝ => walkValue x j := by
    intro j
    unfold walkValue
    exact Finset.measurable_sum _ fun i _ =>
      Measurable.ite (MeasurableSet.const _) (measurable_pi_apply i) measurable_const
  have hsm : Measurable signAt := by
    unfold signAt
    exact Measurable.ite (measurableSet_lt measurable_id measurable_const) measurable_const
      (Measurable.ite (measurableSet_lt measurable_const measurable_id) measurable_const
        measurable_const)
  have hmeas : ∀ s : Fin (n + 1) → Fin 3, MeasurableSet (region (n := n) s) := by
    intro s
    have : region (n := n) s = ⋂ j, {x | signAt (walkValue x j) = s j} := by
      ext x
      simp [region]
    rw [this]
    exact MeasurableSet.iInter fun j => (hsm.comp (hwalk j)) (measurableSet_singleton (s j))
  rw [hset]
  exact measure_biUnion_finset (fun s _ t _ h => hd s t h) (fun s _ => hmeas s)
