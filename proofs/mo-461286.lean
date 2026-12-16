import OMAStatements.S_mo_461286
import Mathlib

/-!
Use two distinct higher-rank classes with zero parameters and trivial twists.
The Euler product is constant one. Changing its value at one preserves
meromorphicity but destroys continuity.
-/

open OMA.S_mo_461286 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_461286.main) := by
  intro h
  let D : HigherRankData := {
    classes := fun _ => Bool
    twist := fun _ x => x
    unramified := fun _ _ => True
    satake := fun _ _ _ => 0 }
  let F : ℂ → ℂ := fun z => if z = 1 then 0 else 1
  have he (z : ℂ) : F =ᶠ[nhdsWithin z {z}ᶜ] (fun _ => 1) := by
    by_cases hz : z = 1
    · subst z
      filter_upwards [self_mem_nhdsWithin] with w hw
      exact if_neg hw
    · filter_upwards [mem_nhdsWithin_of_mem_nhds (isOpen_ne.mem_nhds hz)] with w hw
      exact if_neg hw
  have hc : @IsContinuation D 1 1 true false ∅ F := by
    constructor
    · intro z _
      exact (analyticAt_const.meromorphicAt).congr (he z).symm
    · refine ⟨1, fun s hs => ?_⟩
      have hs' : s ≠ 1 := by
        intro e
        simp [e] at hs
      simp [localFactor, satake, D, F, hs', hasProd_one]
  have ha := @h D 1 1 true false (by
    intro e t
    cases e
    change true ≠ false
    decide) ∅ (by intro p _; exact ⟨trivial, trivial⟩) F hc 1 rfl
  have ht := ha.continuousAt.continuousWithinAt (s := ({1} : Set ℂ)ᶜ)
  have eq : F 1 = 1 := tendsto_nhds_unique ht (tendsto_const_nhds.congr' (he 1).symm)
  simp [F] at eq
