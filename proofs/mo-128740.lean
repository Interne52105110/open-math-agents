import OMAStatements.S_mo_128740
import Mathlib

/-!
The difference map vanishes exactly on compatible families.
Exactness supplies a gluing, and injectivity of restriction gives uniqueness.
-/

open OMA.S_mo_128740 CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace TopCat in
theorem OMA.solution : type_of% @OMA.S_mo_128740.main := by
  intro X P
  rw [TopCat.Presheaf.isSheaf_iff_isSheafUniqueGluing]
  simp_rw [← Preadditive.mono_iff_isZero_kernel, AddCommGrpCat.mono_iff_injective,
    ← ShortComplex.exact_iff_isZero_homology, ShortComplex.ab_exact_iff]
  have compat {ι : Type _} (U : ι → Opens X) (s : ∀ i, P.obj (op (U i))) :
      P.IsCompatible U s ↔ difference P U s = 0 := by
    constructor
    · intro h
      funext i j
      exact sub_eq_zero.mpr (h i j)
    · intro h i j
      exact sub_eq_zero.mp (congrFun (congrFun h i) j)
  constructor
  · intro h ι U
    constructor
    · intro a b hab
      have hz : difference P U (restriction P U b) = 0 :=
        ConcreteCategory.congr_hom (augmentedCech P U).zero b
      exact (h U _ ((compat U _).mpr hz)).unique
        (fun i => congrFun hab i) (fun _ => rfl)
    · intro s hs
      obtain ⟨x, hx, _⟩ := h U s ((compat U s).mpr hs)
      exact ⟨x, funext hx⟩
  · intro h ι U s hs
    obtain ⟨x, hx⟩ := (h ι U).2 s ((compat U s).mp hs)
    exact ⟨x, fun i => congrFun hx i, fun y hy => (h ι U).1 ((funext hy).trans hx.symm)⟩
