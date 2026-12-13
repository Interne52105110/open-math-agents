import OMAStatements.S_mo_500399
import Mathlib

/-!
Every arrow of a disjoint union lies in a single component. Package the unique component lift as a sigma lift and reflect its factorization through the inclusion.
-/

open CategoryTheory in
theorem OMA.solution : type_of% @OMA.S_mo_500399.main := by
  intro I E D _ _ γ h
  rintro ⟨i,x⟩ y g
  change Sigma.SigmaHom (C := D) ⟨i,(γ i).obj x⟩ y at g
  cases g with
  | @mk _ _ z g =>
    let P := {p : (x' : E i) × (x ⟶ x') // (γ i).obj p.1 = z}
    let pack : P → {p : (x' : Σ j, E j) × ((⟨i,x⟩ : Σ j, E j) ⟶ x') //
        (Sigma.Functor.sigma γ).obj p.1 = ⟨i,z⟩} :=
      fun p => ⟨⟨⟨i,p.1.1⟩, Sigma.SigmaHom.mk p.1.2⟩,
        congrArg (fun w : D i => (⟨i,w⟩ : Σ j, D j)) p.2⟩
    have test (p : P) :
        (Sigma.Functor.sigma γ).map (pack p).1.2 ≫ eqToHom (pack p).2 =
          Sigma.SigmaHom.mk g ↔ (γ i).map p.1.2 ≫ eqToHom p.2 = g := by
      let F : D i ⥤ Σ j, D j := Sigma.incl i
      rw [← F.map_injective.eq_iff, F.map_comp, eqToHom_map]
      rfl
    obtain ⟨p,hp,hu⟩ := h i x z g
    refine ⟨pack p, (test p).mpr hp, ?_⟩
    rintro ⟨⟨b,f⟩,e⟩ he
    change Sigma.SigmaHom (C := E) ⟨i,x⟩ b at f
    cases f with
    | @mk _ _ b f =>
      have eb : (γ i).obj b = z := by
        change (⟨i,(γ i).obj b⟩ : Σ j, D j) = ⟨i,z⟩ at e
        exact eq_of_heq (Sigma.mk.inj e).2
      let q : P := ⟨⟨b,f⟩,eb⟩
      exact congrArg pack (hu q ((test q).mp he))
