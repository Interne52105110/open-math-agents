import OMAStatements.S_mo_365605
import Mathlib

/-!
Apply constancy on preconnected sets to each component.
Any inhabited fiber gives the required open set.
-/

theorem OMA.solution : type_of% @OMA.S_mo_365605.main := by
  intro X Y _ f hf
  refine ⟨fun _ hs _ hx _ hy => hf.apply_eq_of_isPreconnected hs hx hy,
    fun _ _ hy => hf.apply_eq_of_isPreconnected isConnected_connectedComponent.isPreconnected
      hy mem_connectedComponent, ?_⟩
  rintro ⟨x⟩
  refine ⟨{z | f z = f x}, hf.isOpen_fiber _, ⟨x, rfl⟩, ?_⟩
  intro y hy z hz
  exact Eq.trans hy (Eq.symm hz)
