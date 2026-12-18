import OMAStatements.S_mo_483541
import Mathlib

/-!
Use one component with g loops, numbering all branches distinctly.
Subdividing the distinguished loop adds one component and one node.
-/

open OMA.S_mo_483541 in
theorem OMA.solution : type_of% @OMA.S_mo_483541.main := by
  rintro (_ | m) hg
  · exact False.elim (Nat.lt_irrefl 0 hg)
  let e := Fintype.equivFin (Option (Fin m) × Bool)
  let c := fun x => ((e x).val : ℂ)
  have hc : Function.Injective c := by
    intro x y h
    apply e.injective
    apply Fin.ext
    exact_mod_cast (show ((e x).val : ℂ) = (e y).val from h)
  let C : Gluing 1 (Option (Fin m)) := fun x => (0, some (c x))
  let D := insertBridge C
  refine ⟨1, m, C, D, ?_, ?_, ?_, ?_, ?_, rfl, ?_⟩
  · refine ⟨by decide, ?_, ?_, ?_⟩
    · intro x y h
      exact hc (Option.some.inj (congrArg Prod.snd h))
    · intro i j
      rw [Subsingleton.elim i j]
    · intro i
      exact ⟨(none, false), (none, true), by simp, Subsingleton.elim _ _, Subsingleton.elim _ _⟩
  · refine ⟨by decide, ?_, ?_, ?_⟩
    · rintro ⟨(_ | (_ | x)), (_ | _)⟩ ⟨(_ | (_ | y)), (_ | _)⟩ <;>
        simp [D, insertBridge, oldPoint, C, hc.eq_iff]
    · intro i j
      fin_cases i <;> fin_cases j
      · exact .refl
      · exact .single ⟨none, false, rfl, rfl⟩
      · exact .single ⟨none, true, rfl, rfl⟩
      · exact .refl
    · intro i
      fin_cases i
      · exact ⟨(none, false), (some none, false), by simp, rfl, rfl⟩
      · exact ⟨(none, true), (some none, true), by simp, rfl, rfl⟩
  · simp only [genus, Fintype.card_option, Fintype.card_fin, Nat.cast_add, Nat.cast_one]
    ring
  · simp only [genus, Fintype.card_option, Fintype.card_fin, Nat.cast_add, Nat.cast_one]
    ring
  · rintro ⟨f⟩
    have := Fintype.card_congr f
    simp at this
  · rintro ⟨(_ | (_ | x)), (_ | _)⟩ <;>
      simp [D, insertBridge, oldPoint, C, bridgeMark]
