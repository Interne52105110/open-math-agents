import OMAStatements.S_mo_377119
import Mathlib

/-!
An element and a subgroup representative act identically at the base point exactly when their quotient stabilizes it. Compare the unique representatives in each direction.
-/

theorem OMA.solution : type_of% @OMA.S_mo_377119.main := by
  intro A X _ _ _ x G
  let S := MulAction.stabilizer A x
  have fac (a : A) (g : G) (h : (g : A) • x = a • x) :
      ∃ s : S, (g : A) * (s : A) = a := by
    refine ⟨⟨(g : A)⁻¹ * a, ?_⟩, mul_inv_cancel_left _ _⟩
    change ((g : A)⁻¹ * a) • x = x
    rw [mul_smul, ← h, inv_smul_smul]
  have act (g : G) (s : S) : ((g : A) * (s : A)) • x = (g : A) • x := by
    rw [mul_smul, show (s : A) • x = x from s.property]
  constructor
  · rintro ⟨hi, hs⟩ y
    obtain ⟨a, rfl⟩ := MulAction.exists_smul_eq A x y
    obtain ⟨⟨g, s⟩, rfl⟩ := hs a
    refine ⟨g, (act g s).symm, ?_⟩
    intro b hb
    obtain ⟨t, ht⟩ := fac _ b hb
    exact congrArg Prod.fst (hi (a₁ := (b, t)) (a₂ := (g, s)) ht)
  · intro h
    constructor
    · rintro ⟨g, s⟩ ⟨b, t⟩ he
      change (g : A) * (s : A) = (b : A) * (t : A) at he
      have e : g = b := (h ((b : A) • x)).unique (by rw [← act g s, he, act]) rfl
      subst b
      exact Prod.ext rfl (Subtype.ext (mul_left_cancel he))
    · intro a
      obtain ⟨g, hg, _⟩ := h (a • x)
      obtain ⟨s, hs⟩ := fac a g hg
      exact ⟨(g, s), hs⟩
