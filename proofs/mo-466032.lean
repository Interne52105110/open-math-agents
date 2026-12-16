import OMAStatements.S_mo_466032
import Mathlib

/-!
Normalize a cocycle by subtracting a coboundary determined by its
values at 001 and 100. The remaining value at 111 is killed by two,
so a real representative is an integral multiple of one half.
-/

open OMA.S_mo_466032 in
theorem OMA.solution : type_of% @OMA.S_mo_466032.main := by
  have two : (1 : G) + 1 = 0 := by decide
  have casesG (x : G) : x = 0 ∨ x = 1 := by revert x; decide
  have hh : halfPeriod + halfPeriod = 0 := by
    unfold halfPeriod
    rw [← AddCircle.coe_add, show (1/2+1/2 : ℝ) = 1 by norm_num]
    exact AddCircle.coe_period _
  refine ⟨measurable_of_countable _, ?_, ?_, ?_⟩
  · intro a b c d
    rcases casesG a with rfl|rfl <;> rcases casesG b with rfl|rfl <;>
      rcases casesG c with rfl|rfl <;> rcases casesG d with rfl|rfl <;>
      simp [generator, two, hh]
  · rintro ⟨f,_,h⟩
    have e := h 1 0 1
    have t := h 1 1 1
    simp [generator, deltaTwo, two] at e t
    have z : halfPeriod = 0 := by
      conv_rhs => rw [← neg_zero, e]
      rw [t]
      abel
    have hn := AddCircle.norm_half_period_eq (p := (1 : ℝ))
    change ‖halfPeriod‖ = _ at hn
    rw [z] at hn
    norm_num at hn
  · intro w _ hw
    have a := hw 0 0 0 0
    have b := hw 0 0 1 0
    have c := hw 0 0 1 1
    have d := hw 1 0 0 1
    have e := hw 1 1 0 0
    have t := hw 1 1 1 1
    simp only [zero_add, add_zero, two] at a b c d e t
    have h0 : w 0 0 0 = 0 := by simpa using a
    have h1 : w 0 1 0 = 0 := by
      calc
        _ = w 0 1 0 - w 0 1 0 + w 0 1 0 - w 0 0 1 + w 0 0 1 := by abel
        _ = 0 := b
    have h2 : w 0 1 1 = -w 0 0 1 := by
      rw [h0] at c
      exact eq_neg_of_add_eq_zero_left (by simpa using c)
    have h3 : w 1 0 1 = w 0 0 1 + w 1 0 0 := by
      calc
        _ = w 0 0 1 + w 1 0 0 -
          (w 0 0 1 - w 1 0 1 + w 1 0 1 - w 1 0 1 + w 1 0 0) := by abel
        _ = _ := by rw [d, sub_zero]
    have h4 : w 1 1 0 = -w 1 0 0 := by
      rw [h0] at e
      calc
        _ = -w 1 0 0 + (w 1 0 0 - 0 + w 1 1 0 - w 1 1 0 + w 1 1 0) := by abel
        _ = _ := by rw [e, add_zero]
    rw [h2,h3,h4] at t
    have torsion (x : Coeff) (hx : x+x = 0) : ∃ n : ℤ, x = n • halfPeriod := by
      obtain ⟨r,rfl⟩ := Quotient.exists_rep x
      change ((r+r : ℝ) : Coeff) = 0 at hx
      obtain ⟨n,hn⟩ := (AddCircle.coe_eq_zero_iff 1).mp hx
      refine ⟨n, ?_⟩
      have hr : r = n • (1/2 : ℝ) := by
        simp only [zsmul_eq_mul] at hn ⊢
        linarith
      rw [hr]
      rfl
    obtain ⟨n,hn⟩ := torsion (w 1 1 1 + w 0 0 1 + w 1 0 0) (by
      convert t using 1
      abel)
    let f : G → G → Coeff := fun x y =>
      if x = 0 then (if y = 0 then 0 else w 0 0 1) else -w 1 0 0
    refine ⟨n,f,measurable_of_countable _,?_⟩
    intro x y z
    rcases casesG x with rfl|rfl <;> rcases casesG y with rfl|rfl <;>
      rcases casesG z with rfl|rfl <;>
      simp [generator, deltaTwo, f, two, h0,h1,h2,h3,h4, ← hn]
    abel
