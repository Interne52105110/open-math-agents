import OMAStatements.S_mo_345980
import Mathlib

/-!
The witnesses compose by multiplication and reverse by inversion.
Left translation respects the relation by associativity.
-/

open OMA.S_mo_345980 in
theorem OMA.solution : type_of% @OMA.S_mo_345980.main := by
  intro G _ P Y _
  have hr : Equivalence (balancedRel G P Y) := by
    constructor
    · rintro ⟨a, y⟩
      exact ⟨1, mul_one a, (one_smul P y).symm⟩
    · rintro ⟨a, x⟩ ⟨b, y⟩ ⟨p, hp, hx⟩
      exact ⟨p⁻¹, by simp [← hp], by simp [hx]⟩
    · rintro ⟨a, x⟩ ⟨b, y⟩ ⟨c, z⟩ ⟨p, hp, hx⟩ ⟨q, hq, hy⟩
      exact ⟨p * q, by simp [← mul_assoc, hp, hq], by rw [hx, hy, mul_smul]⟩
  let s := Setoid.mk (balancedRel G P Y) hr
  let act (g : G) : Quotient s → Quotient s :=
    Quotient.map (fun t : G × Y => (g * t.1, t.2)) (by
      rintro ⟨a, x⟩ ⟨b, y⟩ ⟨p, hp, hx⟩
      exact ⟨p, (mul_assoc g a p.val).trans (congrArg (g * ·) hp), hx⟩)
  refine ⟨hr, act, fun _ _ _ => rfl, ?_, ?_⟩
  · intro q
    refine Quotient.inductionOn q ?_
    rintro ⟨a, x⟩
    change Quotient.mk s (1 * a, x) = Quotient.mk s (a, x)
    rw [one_mul]
  · intro g h q
    refine Quotient.inductionOn q ?_
    rintro ⟨a, x⟩
    change Quotient.mk s (g * h * a, x) = Quotient.mk s (g * (h * a), x)
    rw [mul_assoc]
