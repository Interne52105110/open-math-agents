import OMAStatements.S_mo_418590
import Mathlib

/-!
Objects is indiscrete, so any two points are inseparable and every map into Objects is continuous.
Arrow carries the topology induced by `parity`, so a map into Arrow is continuous iff its composite
with `parity` is; this handles identities, inversion and multiplication (parity is additive along
composable pairs). A continuous section `η` would make `parity ∘ η` a continuous map from an
indiscrete space to the discrete Bool that is not constant, which is impossible.
-/

open OMA.S_mo_418590 in
theorem OMA.solution : type_of% @OMA.S_mo_418590.main := by
  have hind : IndiscreteTopology Objects := ⟨rfl⟩
  have hpar : Continuous parity := continuous_induced_dom
  refine ⟨fun x y => SeparationQuotient.mk_eq_mk.mp (Subsingleton.elim _ _),
    continuous_of_indiscreteTopology, continuous_of_indiscreteTopology, ?_, ?_, ?_, ?_⟩
  · apply continuous_induced_rng.2
    have h : parity ∘ identities = fun _ => false := by
      funext x
      simp [parity, identities]
    rw [h]
    exact continuous_const
  · apply continuous_induced_rng.2
    have h : parity ∘ inversion = parity := by
      funext a
      simp [parity, inversion, Bool.xor_comm]
    rw [h]
    exact hpar
  · apply continuous_induced_rng.2
    have h : parity ∘ multiplication =
        (fun q : Bool × Bool => Bool.xor q.1 q.2) ∘
          (fun p : Composable => (parity p.1.1, parity p.1.2)) := by
      funext p
      obtain ⟨⟨⟨⟨a⟩, ⟨b⟩⟩, ⟨⟨c⟩, ⟨d⟩⟩⟩, h⟩ := p
      cases h
      cases a <;> cases b <;> cases d <;> rfl
    rw [h]
    exact continuous_of_discreteTopology.comp
      ((hpar.comp (continuous_fst.comp continuous_subtype_val)).prodMk
        (hpar.comp (continuous_snd.comp continuous_subtype_val)))
  · rintro ⟨r, η, hη, hx⟩
    have hc : Continuous (parity ∘ η) := continuous_induced_rng.1 hη
    have hp : ∀ x, parity (η x) = Bool.xor r.down x.down := fun x => by
      unfold parity
      rw [(hx x).1, (hx x).2]
    have ho : IsOpen ((parity ∘ η) ⁻¹' {true}) := (isOpen_discrete _).preimage hc
    obtain ⟨b⟩ := r
    rcases (IndiscreteTopology.isOpen_iff _).1 ho with h | h
    · have h1 : (ULift.up (!b) : Objects) ∈ (parity ∘ η) ⁻¹' {true} := by
        show parity (η _) = true
        rw [hp]
        cases b <;> rfl
      rw [h] at h1
      exact h1
    · have h1 : (ULift.up b : Objects) ∈ (parity ∘ η) ⁻¹' {true} := by
        rw [h]
        trivial
      have h2 : parity (η (ULift.up b)) = true := h1
      rw [hp] at h2
      cases b <;> exact absurd h2 (by decide)
