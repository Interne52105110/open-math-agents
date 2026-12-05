import OMAStatements.S_mo_338595
import Mathlib

/-!
Choose paths from `o` to every object and transport the base points along them. Both fibers are
then identified with `G`, which gives the isomorphism; the holonomy hypothesis (after closing the
paths into loops at `o`) shows that it intertwines the transports, and it is forced by the
three conditions.
-/

open CategoryTheory in
theorem OMA.solution : type_of% @OMA.S_mo_338595.main := by
  intro X _ G _ P Q o connected p q hol
  have path : ∀ y, o ⟶ y := fun y => (connected y).some
  have auxP : ∀ (y) (c : o ⟶ y) (g : G), P.move c p = P.act (P.move (path y) p) g ↔
      P.move (c ≫ Groupoid.inv (path y)) p = P.act p g := by
    intro y c g
    have key : P.move (Groupoid.inv (path y)) (P.act (P.move (path y) p) g) = P.act p g := by
      rw [P.equivariant, ← P.comp, Groupoid.comp_inv, P.ident]
    rw [P.comp, ← key]
    exact (P.move (Groupoid.inv (path y))).injective.eq_iff.symm
  have auxQ : ∀ (y) (c : o ⟶ y) (g : G), Q.move c q = Q.act (Q.move (path y) q) g ↔
      Q.move (c ≫ Groupoid.inv (path y)) q = Q.act q g := by
    intro y c g
    have key : Q.move (Groupoid.inv (path y)) (Q.act (Q.move (path y) q) g) = Q.act q g := by
      rw [Q.equivariant, ← Q.comp, Groupoid.comp_inv, Q.ident]
    rw [Q.comp, ← key]
    exact (Q.move (Groupoid.inv (path y))).injective.eq_iff.symm
  have H : ∀ (y) (c : o ⟶ y) (g : G), P.move c p = P.act (P.move (path y) p) g ↔
      Q.move c q = Q.act (Q.move (path y) q) g := by
    intro y c g
    rw [auxP, auxQ]
    exact hol _ g
  obtain ⟨e, he⟩ : ∃ e : ∀ y, P.F y ≃ Q.F y, ∀ y g,
      e y (P.act (P.move (path y) p) g) = Q.act (Q.move (path y) q) g :=
    ⟨fun y => (Equiv.ofBijective _ (P.principal (P.move (path y) p))).symm.trans
      (Equiv.ofBijective _ (Q.principal (Q.move (path y) q))), fun y g => by
        simp only [Equiv.trans_apply, Equiv.ofBijective_symm_apply_apply,
          Equiv.ofBijective_apply]⟩
  refine ⟨e, ⟨?_, ?_, ?_⟩, ?_⟩
  · obtain ⟨g0, hg0⟩ := (P.principal (P.move (path o) p)).2 p
    have h' := (H o (𝟙 o) g0).1 (by rw [P.ident, hg0])
    rw [Q.ident] at h'
    calc e o p = e o (P.act (P.move (path o) p) g0) := by rw [hg0]
      _ = Q.act (Q.move (path o) q) g0 := he o g0
      _ = q := h'.symm
  · intro y a g
    obtain ⟨g1, rfl⟩ := (P.principal (P.move (path y) p)).2 a
    rw [P.assoc, he, he, Q.assoc]
  · intro x y a b
    obtain ⟨g, rfl⟩ := (P.principal (P.move (path x) p)).2 b
    obtain ⟨k, hk⟩ := (P.principal (P.move (path y) p)).2 (P.move (path x ≫ a) p)
    have hQ := (H y (path x ≫ a) k).1 hk.symm
    rw [P.equivariant, ← P.comp, ← hk, P.assoc, he, he, Q.equivariant, ← Q.comp, hQ, Q.assoc]
  · rintro e' ⟨h1, h2, h3⟩
    funext y
    ext b
    obtain ⟨g, rfl⟩ := (P.principal (P.move (path y) p)).2 b
    rw [h2, h3, h1, he]
