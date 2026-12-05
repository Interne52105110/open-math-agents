import OMAStatements.S_mo_470464
import Mathlib

/-!
Take A = Unit, B = Multiplicative (ZMod 2), C = Multiplicative (ZMod 3) and h constant.
With φ (1) = ofAdd 1, φ (s) = 1 for the generator s, the maps f a = φ (s * a) and
g a = φ s * φ a are related by one step. On Unit every step relates F () = c to G () = c * c,
so the property (F () = 1 ↔ G () = 1) is preserved by the generated equivalence, but it
fails for f ∘ h and g ∘ h.
-/

theorem OMA.solution : type_of% @OMA.S_mo_470464.main := by
  obtain ⟨φ, hφ1, hφs⟩ : ∃ φ : Multiplicative (ZMod 2) → Multiplicative (ZMod 3),
      φ 1 = Multiplicative.ofAdd 1 ∧ φ (Multiplicative.ofAdd 1) = 1 :=
    ⟨fun b => if b = 1 then Multiplicative.ofAdd 1 else 1, by decide, by decide⟩
  refine ⟨Unit, Multiplicative (ZMod 2), Multiplicative (ZMod 3), inferInstance, inferInstance,
    inferInstance, fun a => φ (Multiplicative.ofAdd 1 * a),
    fun a => φ (Multiplicative.ofAdd 1) * φ a, fun _ => 1, ?_, ?_⟩
  · exact Relation.EqvGen.rel _ _ ⟨Multiplicative.ofAdd 1, φ, fun _ => rfl, fun _ => rfl⟩
  · intro hE
    have key : ∀ F G : Unit → Multiplicative (ZMod 3),
        Relation.EqvGen (@OMA.S_mo_470464.cohomRel Unit (Multiplicative (ZMod 3)) _ _) F G →
          (F () = 1 ↔ G () = 1) := by
      intro F G hFG
      induction hFG with
      | rel F G hr =>
        obtain ⟨x, ψ, h1, h2⟩ := hr
        obtain ⟨⟩ := x
        have e1 : F () = ψ () := h1 ()
        have e2 : G () = ψ () * ψ () := h2 ()
        rw [e1, e2]
        generalize ψ () = c
        revert c
        decide
      | refl F => exact Iff.rfl
      | symm F G _ ih => exact ih.symm
      | trans F G K _ _ ih1 ih2 => exact ih1.trans ih2
    have hk := key _ _ hE
    beta_reduce at hk
    rw [mul_one, hφs, hφ1, one_mul] at hk
    exact absurd (hk.mp rfl) (by decide)
