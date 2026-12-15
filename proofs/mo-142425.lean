import OMAStatements.S_mo_142425
import Mathlib

/-!
Separate the two low degrees and use the comparison in higher degrees.
Place single contributions at degrees one and two to realize the prescribed gap.
-/

open OMA.S_mo_142425 in
theorem OMA.solution : type_of% @OMA.S_mo_142425.main := by
  have forward : ∀ P m, ModuleRegular P m → SheafRegular P m := by
    intro P m h j hj d hd
    rw [P.serre_comparison j hj]
    exact h _ _ (by omega)
  have crit : ∀ P m, ModuleRegular P m ↔ SheafRegular P m ∧
      (∀ d : Int, d > m → P.dimH 0 d = 0) ∧
      (∀ d : Int, d ≥ m → P.dimH 1 d = 0) := by
    intro P m
    constructor
    · intro h
      exact ⟨forward P m h, fun d hd => h 0 d (by omega), fun d hd => h 1 d (by omega)⟩
    · rintro ⟨hs, h0, h1⟩ (_ | _ | i) d hd
      · exact h0 d (by omega)
      · exact h1 d (by omega)
      · rw [← P.serre_comparison (i + 1) (by omega)]
        exact hs _ (by omega) d (by omega)
  refine ⟨forward, crit, ?_, ?_, ?_⟩
  · intro P h0 h1 m
    exact ⟨forward P m, fun h => (crit P m).mpr ⟨h, fun d _ => h0 d, fun d _ => h1 d⟩⟩
  · intro P r
    refine ⟨fun _ => Iff.rfl, ?_⟩
    intro hn m hm h
    have hh := h 1 (r - 1) (by omega)
    exact hn (by simpa [truncateProfile, show r - 1 < r by omega] using hh)
  · intro r hr
    let P : CohomologyProfile := {
      dimH := fun i d => if i = 1 ∧ d = r - 1 then 1 else
        if i = 2 ∧ d = -1 then 1 else 0
      dimSheafH := fun j d => if j = 0 ∧ d = r - 1 then 1 else
        if j = 1 ∧ d = -1 then 1 else 0
      dimMod := fun _ => 0
      serre_comparison := by
        intro j hj d
        split_ifs <;> omega
      exact_euler := by
        intro d
        simp }
    refine ⟨P, ?_, ?_, ?_, ?_⟩
    · intro j hj d hd
      dsimp [P]
      split_ifs <;> omega
    · intro h
      have hh := h 1 le_rfl (-1) (by decide)
      simp [P] at hh
    · intro i d hd
      dsimp [P]
      split_ifs <;> omega
    · intro m hm h
      have hh := h 1 (r - 1) (by omega)
      simp [P] at hh
