import OMAStatements.S_mo_228442
import Mathlib

/-!
Evaluate the coordinate at the identity of the interval. Naturality
recovers every coordinate by precomposition, and the two constant
families are recovered from the terminal simplex.
-/

open OMA.S_mo_228442 CategoryTheory CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory Simplicial Opposite in
theorem OMA.solution : type_of% @OMA.S_mo_228442.main := by
  intro X Y Z f g
  let F (K : SSet.{0}) (c : CobarCone f g K) : PathCone f g K :=
    { left := pointSection K ≫ c.left ⦋0⦌
      right := pointSection K ≫ c.right ⦋0⦌
      path := c.coord ⦋1⦌ (𝟙 _)
      path_left := by
        rw [pathEndpoint, Category.assoc, c.coord_natural, Category.comp_id,
          c.coord_left, Category.assoc]
      path_right := by
        rw [pathEndpoint, Category.assoc, c.coord_natural, Category.comp_id,
          c.coord_right, Category.assoc] }
  have hf (K : SSet.{0}) (n : SimplexCategory) :
      along K (SimplexCategory.const n ⦋0⦌ 0) =
        fst K (simplex n) ≫ pointSection K := by
    apply CartesianMonoidalCategory.hom_ext
    · simp [along, pointSection]
    · exact SSet.stdSimplex.ext₀
  have he (K : SSet.{0}) (n : SimplexCategory) (i : Fin 2) :
      along K (endpoint n i) = fst K (simplex n) ≫ pathEndpoint K i := by
    rw [pathEndpoint, ← Category.assoc, ← hf, along, along, along,
      ← MonoidalCategory.whiskerLeft_comp, ← SSet.stdSimplex.map_comp]
    rfl
  let G (K : SSet.{0}) (c : PathCone f g K) : CobarCone f g K :=
    { left := fun n => fst K (simplex n) ≫ c.left
      right := fun n => fst K (simplex n) ≫ c.right
      coord := fun _ b => along K b ≫ c.path
      left_natural := by intros; simp [along]
      right_natural := by intros; simp [along]
      coord_natural := by
        intros
        rw [along, along, along, ← Category.assoc, ← MonoidalCategory.whiskerLeft_comp,
          ← SSet.stdSimplex.map_comp]
      coord_left := by intro n; rw [he, Category.assoc, c.path_left, Category.assoc]
      coord_right := by intro n; rw [he, Category.assoc, c.path_right, Category.assoc] }
  let e (K : SSet.{0}) : CobarCone f g K ≃ PathCone f g K :=
    { toFun := F K
      invFun := G K
      left_inv := by
        intro c
        have hl : (fun n => fst K (simplex n) ≫ pointSection K ≫ c.left ⦋0⦌) = c.left := by
          funext n
          rw [← Category.assoc, ← hf, c.left_natural]
        have hr : (fun n => fst K (simplex n) ≫ pointSection K ≫ c.right ⦋0⦌) = c.right := by
          funext n
          rw [← Category.assoc, ← hf, c.right_natural]
        have hc : (fun n (b : n ⟶ ⦋1⦌) => along K b ≫ c.coord ⦋1⦌ (𝟙 _)) = c.coord := by
          funext n b
          rw [c.coord_natural, Category.comp_id]
        cases c
        dsimp only [F,G] at hl hr hc ⊢
        congr 1
      right_inv := by
        intro c
        cases c
        simp [F, G, along, pointSection, CategoryTheory.Functor.map_id SSet.stdSimplex.{0}] }
  refine ⟨NatIso.ofComponents (fun n => (e (simplex n.unop)).toIso) ?_⟩
  intro m n a
  ext c
  let u := SSet.stdSimplex.map a.unop
  change F _ (CobarCone.precomp u c) = PathCone.precomp u (F _ c)
  have hp : pointSection (simplex n.unop) ≫ u ▷ simplex ⦋0⦌ =
      u ≫ pointSection (simplex m.unop) := by
    apply CartesianMonoidalCategory.hom_ext
    · simp [pointSection]
    · exact SSet.stdSimplex.ext₀
  simp only [F, CobarCone.precomp, PathCone.precomp, ← Category.assoc, hp]
