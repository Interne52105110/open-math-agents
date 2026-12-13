import OMAStatements.S_mo_207603
import Mathlib

/-!
Descend translation to the orbit quotient. An orbit predicate detects equality there, and freeness on the second coordinate forces a trivial stabilizer.
-/

open OMA.S_mo_207603 in
theorem OMA.solution : type_of% @OMA.S_mo_207603.main := by
  intro A Y _ G _ free
  have tr : ∀ p q r : A × Y, DiagRel G p q → DiagRel G q r → DiagRel G p r := by
    rintro p _ _ ⟨g, rfl⟩ ⟨h, rfl⟩
    exact ⟨h * g, by simp [mul_assoc, mul_smul]⟩
  have sy : ∀ p q : A × Y, DiagRel G p q → DiagRel G q p := by
    rintro p _ ⟨g, rfl⟩
    exact ⟨g⁻¹, by simp⟩
  let act := fun a : A => Quot.lift (r := DiagRel G (Y := Y))
    (fun p : A × Y => Quot.mk (DiagRel G) (a * p.1, p.2))
    (by
      rintro p _ ⟨g, rfl⟩
      apply Quot.sound
      exact ⟨g, by simp [mul_left_comm]⟩)
  refine ⟨?_, act, fun _ _ _ => rfl, ?_, ?_⟩
  · intro g p hp
    exact free g p.2 (congrArg Prod.snd hp)
  · intro a x
    refine Quot.inductionOn x ?_
    rintro ⟨b, y⟩ h
    let P : Quot (DiagRel G (Y := Y)) → Prop := Quot.lift (DiagRel G (b, y))
      (fun p q hp => propext ⟨fun h' => tr _ p q h' hp, fun h' => tr _ q p h' (sy p q hp)⟩)
    have hh : P (act a (Quot.mk _ (b, y))) := by
      rw [h]
      exact ⟨1, by simp⟩
    change DiagRel G (b, y) (a * b, y) at hh
    obtain ⟨g, hg⟩ := hh
    have hg1 := free g y (congrArg Prod.snd hg)
    subst g
    exact mul_right_cancel (show a * b = (1 : A) * b from (congrArg Prod.fst hg).symm)
  · rintro ⟨g, hg⟩ ⟨y⟩ φ hφ ⟨c, hc⟩
    have eq : act g.val (Quot.mk _ (1, g • y)) = Quot.mk _ (1, y) := by
      apply Quot.sound
      exact ⟨g⁻¹, by simp⟩
    have he := hφ g.val (Quot.mk _ (1, g • y))
    rw [eq, hc, hc] at he
    exact hg (Subtype.ext (mul_right_cancel (show g.val * c = (1 : A) * c by rw [← he, one_mul])))
