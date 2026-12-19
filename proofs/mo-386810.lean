import OMAStatements.S_mo_386810
import Mathlib

/-!
The cocycle identity on alternating indices identifies the two correction terms for inverses. All remaining identities are additive.
-/

open OMA.S_mo_386810 in
theorem OMA.solution : type_of% @OMA.S_mo_386810.main := by
  intro X I A _ U c h
  unfold comp
  have za := Lean.Grind.AddCommMonoid.zero_add (M := A)
  have az := Lean.Grind.AddCommMonoid.add_zero (M := A)
  have assoc := Lean.Grind.AddCommMonoid.add_assoc (M := A)
  have comm := Lean.Grind.AddCommMonoid.add_comm (M := A)
  have neg := Lean.Grind.AddCommGroup.neg_add_cancel (M := A)
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro x i j hi hj a
    obtain ⟨h1,h2⟩ := h.1 x i j hi hj
    have H := h.2 x i j i j hi hj hi hj
    rw [h1,h2,az,az] at H
    refine ⟨by rw [h1,za,az], by rw [h2,az,az], -a + -(c i j i), ?_, ?_⟩
    · rw [← assoc,comm a,neg,za,neg]
    · rw [comm _ a,← assoc,comm a,neg,za,← H,neg]
  · intro x i j k l hi hj hk hl a b d
    rw [assoc (a+b) (c i j k),comm (c i j k) d,assoc,assoc d,h.2 x i j k l hi hj hk hl]
    simp only [assoc]
  · intro i j k
    rw [za,za]
  · intro s i j k w
    rw [eq_comm (a := w) (b := _ - _), Lean.Grind.AddCommGroup.sub_eq_iff]
