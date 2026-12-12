import OMAStatements.S_mo_333717
import Mathlib

/-!
A nontrivial clopen set has a continuous zero-one indicator. Its two values rule out constancy and its value one persists in every power.
-/

theorem OMA.solution : type_of% @OMA.S_mo_333717.main := by
  classical
  intro X _ R _ _ _ _ h
  have hn : ¬ PreconnectedSpace X := fun hc => h hc.isPreconnected_univ
  rw [preconnectedSpace_iff_clopen] at hn
  obtain ⟨s, hs⟩ := not_forall.mp hn
  obtain ⟨hs, hne⟩ := Classical.not_imp.mp hs
  obtain ⟨h₁, h₂⟩ := not_or.mp hne
  obtain ⟨x, hx⟩ := Set.nonempty_iff_ne_empty.mpr h₁
  obtain ⟨y, hy⟩ := not_forall.mp (fun hall : ∀ z, z ∈ s => h₂ (Set.eq_univ_of_forall hall))
  let e : C(X, R) := ⟨fun z => if z ∈ s then 1 else 0,
    Continuous.if (by change ∀ a ∈ frontier s, (1 : R) = 0; rw [hs.frontier_eq]; simp) continuous_const continuous_const⟩
  have ex : e x = 1 := if_pos hx
  have ey : e y = 0 := if_neg hy
  refine ⟨e, ?_, ?_, ?_⟩
  · ext z
    by_cases hz : z ∈ s <;> simp [e, hz]
  · intro k _ he
    have hx' := DFunLike.congr_fun he x
    simp [ex] at hx'
  · rintro ⟨r, hr⟩
    rw [hr] at ex ey
    exact one_ne_zero (ex.symm.trans ey)
