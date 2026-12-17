import OMAStatements.S_mo_450746
import Mathlib

/-!
Totalize each partial operation using its first argument as fallback.
This preserves closed sets and therefore their intersections.
-/

open OMA.S_mo_450746 FirstOrder in
theorem OMA.solution : type_of% @OMA.S_mo_450746.main := by
  intro ι ops
  let _ := graphStructure ops
  let f := fun n (r : ι n) xs => (ops n r xs).getD (xs 0)
  have hg (n) (r : ι n) xs (v : Fin 1 → Ordinal) :
      (graphFormula n r).Realize xs v ↔ ops n r xs = some (v 0) := by
    let t : Fin (n + 2) → (graphLanguage ι).Term (Fin (n + 1) ⊕ Fin 1) :=
      Fin.lastCases (.var (.inr 0)) (fun i => .var (.inl i))
    let w := fun i => (t i).realize (Sum.elim xs v)
    change ops n r (Fin.init w) = some (w (Fin.last (n + 1))) ↔ _
    have hi : Fin.init w = xs := by
      funext i
      simp [Fin.init, w, t]
    rw [hi]
    simp [w, t]
  have hc (S : Set Ordinal) : OpClosed ops S ↔
      ∀ n r xs, (∀ i, xs i ∈ S) → f n r xs ∈ S := by
    constructor
    · intro h n r xs hx
      unfold f
      cases he : ops n r xs with
      | none => exact hx 0
      | some y => exact h n r xs y hx he
    · intro h n r xs y hx he
      simpa [f, he] using h n r xs hx
  refine ⟨f, fun n r xs y => hg n r xs (fun _ => y), ?_, hc, ?_⟩
  · intro n r xs h
    obtain ⟨y, hy⟩ := Language.BoundedFormula.realize_ex.mp h
    have he := (hg n r xs _).mp hy
    apply (hg n r xs _).mpr
    simp [f, he]
  · intro A
    exact congrArg (fun P => hull P A) (funext fun S => propext (hc S))
