import OMAStatements.S_mo_405567
import Mathlib

/-!
Diagonal membership gives a contradiction. The inverse equivalence undoes both induced maps.
-/

theorem OMA.solution : type_of% @OMA.S_mo_405567.main := by
  have diag : ∀ (α : Type) (f : α → Set α), {a : α | a ∉ f a} ∉ Set.range f := by
    rintro α f ⟨x, hx⟩
    have e : x ∈ f x ↔ x ∉ f x := Set.ext_iff.mp hx x
    exact (fun hn => hn (e.mpr hn)) (fun hx => e.mp hx hx)
  have ns : ∀ (α : Type) (f : α → Set α), ¬ Function.Surjective f :=
    fun α f h => diag α f (h _)
  refine ⟨diag, ns, fun α => ⟨fun e => ns α e e.surjective⟩, ?_⟩
  intro α β j
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · intro S
    simp [Set.image_image]
  · intro S
    simp [Set.image_image]
  · intro z
    exact Sym2.inductionOn z fun x y => by simp
  · intro z
    exact Sym2.inductionOn z fun x y => by simp
