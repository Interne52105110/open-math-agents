import OMAStatements.S_mo_438419
import Mathlib

/-!
Disproof. Take `X = Δ[1]`, `M = Δ[0]` mapped to the vertex `1`, and the anodyne horn inclusion
`Λ[1, 0] ⟶ Δ[1]` viewed as a map in the slice over `Δ[1]`. The pullback of `Λ[1, 0]` along the
vertex `1` has no `0`-simplex, while the pullback of `Δ[1]` has one. The pulled back map `g` is
then trivially a Kan fibration (horns have a vertex), so if it were anodyne it would lift against
itself, giving a map from a nonempty simplicial set to an empty one.
-/

open CategoryTheory Limits Simplicial SSet.modelCategoryQuillen in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_438419.main) := by
  intro h
  let φ : Δ[0] ⟶ Δ[1] := SSet.const (SSet.stdSimplex.obj₀Equiv.symm 1)
  let A : Over Δ[1] := Over.mk Λ[1, 0].ι
  let B : Over Δ[1] := Over.mk (𝟙 Δ[1])
  let f : A ⟶ B := Over.homMk Λ[1, 0].ι
  have hg := h Δ[1] Δ[0] φ f (SSet.anodyneExtensions.horn_ι 0)
  have hP : ∀ x : (((Over.pullback φ).obj A).left).obj (Opposite.op ⦋0⦌), False := by
    intro x
    have hc : (pullback.fst A.hom φ ≫ A.hom).app (Opposite.op ⦋0⦌) x =
        (pullback.snd A.hom φ ≫ φ).app (Opposite.op ⦋0⦌) x := by
      rw [pullback.condition]
    rw [NatTrans.comp_app_apply, NatTrans.comp_app_apply] at hc
    have hmem : φ.app (Opposite.op ⦋0⦌) ((pullback.snd A.hom φ).app (Opposite.op ⦋0⦌) x) ∈
        (SSet.horn 1 0).obj (Opposite.op ⦋0⦌) := by
      rw [← hc]
      exact ((pullback.fst A.hom φ).app (Opposite.op ⦋0⦌) x).2
    rw [SSet.mem_horn_iff_notMem_range] at hmem
    obtain ⟨j, hj, hjr⟩ := hmem
    fin_cases j
    · exact hj rfl
    · exact hjr ⟨0, rfl⟩
  have hfib : HomotopicalAlgebra.fibrations SSet ((Over.pullback φ).map f).left := by
    rw [SSet.modelCategoryQuillen.fibrations_eq]
    intro X Y i hi
    simp only [SSet.modelCategoryQuillen.J, MorphismProperty.iSup_iff] at hi
    obtain ⟨n, ⟨i⟩⟩ := hi
    refine ⟨fun {t _} _ => (hP (t.app (Opposite.op ⦋0⦌)
      ⟨SSet.stdSimplex.obj₀Equiv.symm i, ?_⟩)).elim⟩
    rw [SSet.mem_horn_iff_notMem_range]
    refine ⟨i.succAbove 0, Fin.succAbove_ne i 0, ?_⟩
    rintro ⟨y, hy⟩
    exact Fin.succAbove_ne i 0 hy.symm
  have hl := hg _ hfib
  have sq : CommSq (𝟙 _) ((Over.pullback φ).map f).left ((Over.pullback φ).map f).left (𝟙 _) :=
    ⟨by rw [Category.id_comp, Category.comp_id]⟩
  obtain ⟨⟨⟨l, -, -⟩⟩⟩ := hl.sq_hasLift sq
  let s0 : Δ[0] ⟶ ((Over.pullback φ).obj B).left :=
    pullback.lift φ (𝟙 _) ((Category.comp_id φ).trans (Category.id_comp φ).symm)
  exact hP ((s0 ≫ l).app (Opposite.op ⦋0⦌) (SSet.stdSimplex.obj₀Equiv.symm 0))
