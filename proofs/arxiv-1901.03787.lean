import OMAStatements.S_arxiv_1901_03787
import Mathlib

/-!
Everything is pointwise natural-number arithmetic with truncated subtraction: the filled
left exponent is c i = min (p - 1) (w.1 i + w.2 i). Each identity of finitely supported
functions is checked pointwise with `ext` and closed by `omega`.
-/

theorem OMA.solution : type_of% @OMA.S_arxiv_1901_03787.main := by
  intro p w hw
  dsimp only
  simp only [OMA.S_arxiv_1901_03787.Admissible, OMA.S_arxiv_1901_03787.Above] at hw ⊢
  refine ⟨fun i => ?_, ⟨(w.1 + w.2).mapRange (min (p - 1)) (Nat.min_zero _) - w.1, fun i => ?_, ?_, ?_⟩, ?_⟩
  · simp only [Finsupp.mapRange_apply, Finsupp.add_apply]
    exact min_le_left _ _
  · simp only [Finsupp.tsub_apply, Finsupp.mapRange_apply, Finsupp.add_apply]
    omega
  · ext i
    simp only [Finsupp.tsub_apply, Finsupp.mapRange_apply, Finsupp.add_apply]
    have := hw i
    omega
  · ext i
    simp only [Finsupp.tsub_apply, Finsupp.mapRange_apply, Finsupp.add_apply]
    have := hw i
    omega
  · rintro x hx ⟨m, hm, h1, h2⟩
    refine ⟨(w.1 + w.2).mapRange (min (p - 1)) (Nat.min_zero _) - x.1, fun i => ?_, ?_, ?_⟩
    · simp only [Finsupp.tsub_apply, Finsupp.mapRange_apply, Finsupp.add_apply]
      omega
    · ext i
      have e1 := DFunLike.congr_fun h1 i
      have e2 := DFunLike.congr_fun h2 i
      simp only [Finsupp.tsub_apply, Finsupp.add_apply] at e1 e2
      simp only [Finsupp.tsub_apply, Finsupp.mapRange_apply, Finsupp.add_apply]
      have := hw i
      have := hx i
      have := hm i
      omega
    · ext i
      have e1 := DFunLike.congr_fun h1 i
      have e2 := DFunLike.congr_fun h2 i
      simp only [Finsupp.tsub_apply, Finsupp.add_apply] at e1 e2
      simp only [Finsupp.tsub_apply, Finsupp.mapRange_apply, Finsupp.add_apply]
      have := hw i
      have := hx i
      have := hm i
      omega
