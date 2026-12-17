import OMAStatements.S_mo_269590
import Mathlib

/-!
Use a constant simplicial set on the power set of the sum of all vertex sets.
Diagonalization rules out an injection. The relative category uses pointwise composition.
-/

open OMA.S_mo_269590 in
theorem OMA.solution : type_of% @OMA.S_mo_269590.main := by
  have H : ∀ (I : Type) (X : I → OMA.S_mo_269590.SSet), ∃ Y : OMA.S_mo_269590.SSet,
      ∀ i, ¬ ∃ f : Y.obj 0 → (X i).obj 0, ∀ a b, f a = f b → a = b := by
    intro I X
    let A := Σ i, (X i).obj 0
    refine ⟨⟨fun _ => Set A, fun _ x => x, fun _ _ => rfl, fun _ _ _ => rfl⟩, ?_⟩
    rintro i ⟨f,h⟩
    let g : Set A → A := fun s => ⟨i,f s⟩
    have hg : Function.Injective g := by
      intro s t e
      apply h
      exact (Sigma.mk.inj e).2 |> eq_of_heq
    let D : Set A := {a | ∃ s, g s = a ∧ a ∉ s}
    have hd : g D ∉ D := by
      rintro ⟨s,e,hn⟩
      have es := hg e
      subst s
      exact hn ⟨D,rfl,hn⟩
    exact hd ⟨D,rfl,hd⟩
  refine ⟨H, ?_, ?_⟩
  · intro J obj ho I p hp
    obtain ⟨Y,hY⟩ := H I (fun i => obj (p i))
    obtain ⟨j,rfl⟩ := ho Y
    obtain ⟨i,rfl⟩ := hp j
    exact hY i ⟨id, fun _ _ e => e⟩
  · intro w
    exact ⟨⟨OMA.S_mo_269590.SSet, MapS, idS, @compS, fun _ => rfl, fun _ => rfl,
      fun _ _ _ => rfl, @w.mem, w.ids, @w.comp⟩, rfl, fun _ _ => rfl,
      fun _ _ _ => Iff.rfl⟩
