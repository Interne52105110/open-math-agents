import OMAStatements.S_mo_490872
import Mathlib

/-!
Map representatives by subgroup inclusion. The two coset relations agree on these representatives, which gives both descent and injectivity.
-/

theorem OMA.solution : type_of% @OMA.S_mo_490872.main := by
  intro H _ G L
  let f : G ⧸ L.subgroupOf G → H ⧸ L :=
    Quotient.map' G.subtype fun a b => by
      simp_rw [QuotientGroup.leftRel_eq]
      exact id
  refine ⟨f, ⟨fun _ => rfl, ?_, ?_⟩, ?_⟩
  · intro g q
    induction q using QuotientGroup.induction_on
    rfl
  · intro a b
    induction a using QuotientGroup.induction_on with
    | _ x =>
      induction b using QuotientGroup.induction_on with
      | _ y =>
        change ((x : H) : H ⧸ L) = ((y : H) : H ⧸ L) → _
        rw [QuotientGroup.eq, QuotientGroup.eq]
        exact id
  · intro u hu
    funext q
    exact QuotientGroup.induction_on q hu.1
