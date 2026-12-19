import OMAStatements.S_mo_376700
import Mathlib

/-!
A nonzero column spans every admissible line. Evaluation detects each cell
in the dual, and the first two cells give different degrees.
-/

open OMA.S_mo_376700 in
theorem OMA.solution : type_of% @OMA.S_mo_376700.main := by
  intro r s hr hs
  have st (j : ℤ) : Nontrivial (stalk r s j) ↔
      ∃ i : ℕ, i ≤ r ∧ j = 2*(i : ℤ) - ((r : ℤ)+s+1) := by
    constructor
    · rintro ⟨f,g,h⟩
      obtain ⟨⟨i,e⟩,_⟩ := Function.ne_iff.mp h
      exact ⟨i.val,by omega,by omega⟩
    · rintro ⟨i,hi,e⟩
      refine ⟨fun _ => 0, fun _ => 1, fun h => ?_⟩
      exact zero_ne_one (congrFun h ⟨⟨i,by omega⟩,by simp; omega⟩)
  have co (j : ℤ) : Nontrivial (costalk r s j) ↔
      ∃ i : ℕ, i ≤ r ∧ j = (r : ℤ)+s+1 - 2*(i : ℤ) := by
    constructor
    · rintro ⟨f,g,h⟩
      have nt : Nontrivial (stalk r s (-j)) := by
        by_contra! h'
        apply h
        apply LinearMap.ext
        intro x
        rw [Subsingleton.elim x 0, map_zero, map_zero]
      obtain ⟨i,hi,e⟩ := (st _).mp nt
      exact ⟨i,hi,by omega⟩
    · rintro ⟨i,hi,e⟩
      refine ⟨LinearMap.proj ⟨⟨i,by omega⟩,by simp; omega⟩,0,fun h => ?_⟩
      exact one_ne_zero (DFunLike.congr_fun h (fun _ => (1:ℂ)))
  refine ⟨?_,?_,by omega,st,co,?_⟩
  · ext L
    simp [fibre]
  · rintro A ha ⟨L,hL⟩
    obtain ⟨i,hi⟩ := Function.ne_iff.mp ha
    change A i ≠ 0 at hi
    have eq (M) (hm : M ∈ fibre A) : M = Submodule.span ℂ {A i} := by
      obtain ⟨⟨v,_,rfl⟩,h⟩ := hm
      obtain ⟨c,hc⟩ := Submodule.mem_span_singleton.mp (h i)
      have hn : c ≠ 0 := by
        intro z
        rw [z,zero_smul] at hc
        exact hi hc.symm
      apply le_antisymm
      · apply (Submodule.span_singleton_le_iff_mem _ _).mpr
        exact Submodule.mem_span_singleton.mpr ⟨c⁻¹,by rw [← hc, inv_smul_smul₀ hn]⟩
      · exact (Submodule.span_singleton_le_iff_mem _ _).mpr (h i)
    exact ⟨L,hL,fun M hm => (eq M hm).trans (eq L hL).symm⟩
  · intro k
    constructor
    · by_cases h : k = -((r:ℤ)+s+1)
      · exact ⟨_,by omega,(st (2-((r:ℤ)+s+1))).mpr ⟨1,hr,by omega⟩⟩
      · exact ⟨_,by omega,(st (-((r:ℤ)+s+1))).mpr ⟨0,by omega,by omega⟩⟩
    · by_cases h : k = (r:ℤ)+s+1
      · exact ⟨_,by omega,(co ((r:ℤ)+s+1-2)).mpr ⟨1,hr,by omega⟩⟩
      · exact ⟨_,by omega,(co ((r:ℤ)+s+1)).mpr ⟨0,by omega,by omega⟩⟩
