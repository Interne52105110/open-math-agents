import OMAStatements.S_mo_278101
import Mathlib

/-!
Use the same embedding of a point into a point twice. A boundary preimage would have an injective derivative from a space with a real direction to the zero space.
-/

open OMA.S_mo_278101 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_278101.main) := by
  intro h
  let Z := Fin 0 → ℝ
  have he : IsC1Embedding (E := Z) (F := Z) (fun _ : Z => (0 : Z)) := by
    refine ⟨?_, contMDiff_const, fun _ x y _ => @Subsingleton.elim Z _ x y⟩
    have e : (fun _ : Z => (0 : Z)) = id := funext fun _ => Subsingleton.elim _ _
    rw [e]
    exact .id
  obtain ⟨W, t, t₂, sc, ch, man, g, _, hg, hb⟩ :=
    h (E := Z) (F := Z) _ _ he he ⟨fun _ => 0, contMDiff_const, fun _ => rfl, fun _ => rfl⟩
  have hm : (0 : Z) ∈ g '' (cobordismModel Z).boundary W := by
    rw [hb]
    exact Or.inl ⟨0, rfl⟩
  obtain ⟨w, _, _⟩ := hm
  obtain ⟨v, hv⟩ := exists_ne (0 : EuclideanSpace ℝ (Fin 1))
  have bad : ((0, v) : Z × EuclideanSpace ℝ (Fin 1)) = (0, 0) :=
    @hg w (0, v) (0, 0) (@Subsingleton.elim Z _ _ _)
  exact hv (congrArg Prod.snd bad)
