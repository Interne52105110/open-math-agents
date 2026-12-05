import OMAStatements.S_mo_381162
import Mathlib

/-!
The reals are uncountable. For a countable language the formulas with one free variable form a
countable set, so the map sending each real to a formula defining its image (if every image were
definable) would be an injection of the reals into a countable set. Likewise an injection of the
reals into a countable type is impossible.
-/

theorem OMA.solution : type_of% @OMA.S_mo_381162.main := by
  have U : ¬ Countable ℝ := fun _ => Cardinal.not_countable_real Set.countable_univ
  refine ⟨?_, ?_⟩
  · intro L _ _ M _ reals hinj
    by_contra hcon
    simp only [not_exists, not_forall, not_not] at hcon
    choose Φ hΦ using hcon
    have hΦi : Function.Injective Φ := by
      intro r s h
      have h1 := hΦ r (reals s)
      have h2 := (hΦ s (reals s)).mpr rfl
      rw [← h] at h2
      exact hinj (h1.mp h2).symm
    have : Countable L.Symbols := by
      show Countable ((Σ l, L.Functions l) ⊕ (Σ l, L.Relations l))
      infer_instance
    exact U hΦi.countable
  · intro M _ reals hinj
    exact U hinj.countable
