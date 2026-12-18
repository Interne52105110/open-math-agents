import OMAStatements.S_mo_429624
import Mathlib

/-!
The degree of a strict transform is `2*d₁+2*d₂+m > 0`, while the exceptional curve has
degree `-1`, so the set of curves of nonpositive degree is exactly `exc`, which is fixed by the
closure. The point over `(b,a)` is not exceptional. The swap facts are direct. Finally any
regular `f` agreeing with the swap off the two points agrees with it at `(b,a)`, where the swap
takes the forbidden value `(a,b)`.
-/

open OMA.S_mo_429624 in
theorem OMA.solution : type_of% @OMA.S_mo_429624.main := by
  intro C P D a b hab d₁ d₂ m hpos lies cl hcl regular hreg F
  have hba : ((b, a) : C × C) ≠ (a, b) := fun h => hab (congrArg Prod.snd h)
  have hset : (fun x => ∃ d, incident a b lies d x ∧ degree d₁ d₂ m d ≤ 0) = exc a b := by
    funext x
    apply propext
    constructor
    · rintro ⟨d, hi, hd⟩
      cases d with
      | none => exact hi
      | some d =>
        have hd' : 2 * (d₁ d : Int) + 2 * (d₂ d : Int) + (m d : Int) ≤ 0 := hd
        have := hpos d
        omega
    · intro hx
      exact ⟨none, hx, (by decide : (-1 : Int) ≤ 0)⟩
  have hF : F = exc a b := by
    show cl (fun x => ∃ d, incident a b lies d x ∧ degree d₁ d₂ m d ≤ 0) = exc a b
    rw [hset, hcl]
  refine ⟨hF, ⟨.inl ⟨(b, a), hba⟩, ?_⟩, ?_, ?_⟩
  · rw [hF]
    intro h
    exact h
  · intro z h1 h2
    refine ⟨?_, ?_, Prod.swap_swap z⟩
    · intro h
      apply h2
      have := congrArg Prod.swap h
      rw [Prod.swap_swap] at this
      exact this
    · intro h
      apply h1
      have := congrArg Prod.swap h
      rw [Prod.swap_swap] at this
      exact this
  · rintro ⟨f, hf, hne, hsw⟩
    have := hreg f hf hsw (b, a) hba
    exact hne _ hba this
