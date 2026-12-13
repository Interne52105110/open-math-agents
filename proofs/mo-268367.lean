import OMAStatements.S_mo_268367
import Mathlib

/-!
Transport the two algebra axioms through Yoneda by precomposing
with the comparison isomorphisms. Full faithfulness lifts the structure
map uniquely and reflects both equalities.
-/

open CategoryTheory OMA.S_mo_268367 in
theorem OMA.solution : type_of% @OMA.S_mo_268367.main := by
  intro C _ T S e hη hμ A
  have aux (a : T.obj A ⟶ A) (b : S.obj (yoneda.obj A) ⟶ yoneda.obj A)
      (h : e.hom.app A ≫ b = yoneda.map a) :
      (T.η.app A ≫ a = 𝟙 A ∧ T.μ.app A ≫ a = T.map a ≫ a) ↔
      (S.η.app (yoneda.obj A) ≫ b = 𝟙 (yoneda.obj A) ∧
        S.μ.app (yoneda.obj A) ≫ b = S.map b ≫ b) := by
    have nat : yoneda.map (T.map a) ≫ e.hom.app A =
        e.hom.app (T.obj A) ≫ S.map (yoneda.map a) := e.hom.naturality a
    have u : S.η.app (yoneda.obj A) ≫ b = yoneda.map (T.η.app A ≫ a) := by
      rw [← hη, Category.assoc, h, Functor.map_comp]
    have v : (e.hom.app (T.obj A) ≫ S.map (e.hom.app A)) ≫
        S.μ.app (yoneda.obj A) ≫ b = yoneda.map (T.μ.app A ≫ a) := by
      rw [← Category.assoc, Category.assoc (e.hom.app (T.obj A)), ← hμ,
        Category.assoc, h, Functor.map_comp]
    have w : (e.hom.app (T.obj A) ≫ S.map (e.hom.app A)) ≫
        S.map b ≫ b = yoneda.map (T.map a ≫ a) := by
      rw [Category.assoc, ← Category.assoc (S.map _), ← Functor.map_comp, h,
        ← Category.assoc, ← nat, Category.assoc, h, Functor.map_comp]
    rw [u, ← yoneda.map_id A,
      ← cancel_epi (e.hom.app (T.obj A) ≫ S.map (e.hom.app A)), v, w]
    exact and_congr yoneda.map_injective.eq_iff.symm yoneda.map_injective.eq_iff.symm
  constructor
  · intro a
    exact (aux a.val (e.inv.app A ≫ yoneda.map a.val) (by simp)).mp a.property
  · intro b
    let a := yoneda.preimage (e.hom.app A ≫ b.val)
    have h : e.hom.app A ≫ b.val = yoneda.map a := (yoneda.map_preimage _).symm
    refine ⟨⟨a, (aux a b.val h).mpr b.property⟩, ?_, ?_⟩
    · change b.val = e.inv.app A ≫ yoneda.map a
      rw [← h]
      simp
    · intro c hc
      apply Subtype.ext
      apply yoneda.map_injective
      change yoneda.map c.val = yoneda.map a
      rw [← h, hc]
      simp
