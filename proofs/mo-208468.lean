import OMAStatements.S_mo_208468
import Mathlib

/-!
A positive strictly decreasing pair has only one representative in its signed permutation orbit in that chamber.
-/

open OMA.S_mo_208468 in
theorem OMA.solution : type_of% @OMA.S_mo_208468.main := by
  have unique : ∀ μ lam : Weight, IsDominantAlgebraic μ →
      IsCohomological μ lam → IsHolomorphicDS lam → lam = Weight.add μ rho := by
    rintro ⟨a,b⟩ ⟨x,y⟩ h ⟨_, ⟨s,t,u⟩, he⟩ ⟨⟨_,hlt⟩,hp⟩
    cases s <;> cases t <;> cases u <;>
      simp [IsDominantAlgebraic, WeylC2.act, Weight.add, rho] at * <;> omega
  refine ⟨?_, ?_, ?_⟩
  · intro μ h
    refine ⟨Weight.add μ rho, ?_, fun l hl => unique μ l h hl.1 hl.2⟩
    have hh : IsHolomorphicDS (Weight.add μ rho) := by
      simp [IsHolomorphicDS, IsDiscreteSeriesParam, IsRegularC2, Weight.add, rho,
        IsDominantAlgebraic] at *
      omega
    exact ⟨⟨hh.1, ⟨false,false,false⟩, rfl⟩, hh⟩
  · intro μ l h hc hh
    obtain rfl := unique μ l h hc hh
    simp [blattnerParam, Weight.add, rho, rhoNMinusRhoC, add_assoc]
  · intro l hc hh
    rw [unique _ l (by exact ⟨le_rfl, le_rfl⟩) hc hh]
    exact ⟨rfl,rfl⟩
