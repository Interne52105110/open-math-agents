import OMAStatements.S_wp_goncharov_conjecture_on_the_cohomology_of_certain_motivic_complexes
import Mathlib

/-!
Zero Bloch spaces force trivial homology. The axioms still allow a rational
summand in degree one at weight two.
-/

open OMA.S_wp_goncharov_conjecture_on_the_cohomology_of_certain_motivic_complexes in
theorem OMA.disproof : ¬ (type_of% @OMA.S_wp_goncharov_conjecture_on_the_cohomology_of_certain_motivic_complexes.main) := by
  intro h
  let F := ULift ℚ
  let H := fun (n : ℕ) (i : ℤ) =>
    (PLift (n = 1 ∧ i = 1) → fTensor F) × (PLift (n = 2 ∧ i = 1) → F)
  have van (n : ℕ) (i : ℤ) (hi : i < 1 ∨ (n : ℤ) < i) (x : H n i) : x = 0 := by
    apply Prod.ext
    · funext p
      obtain ⟨hn, he⟩ := p.down
      omega
    · funext p
      obtain ⟨hn, he⟩ := p.down
      omega
  let D : GoncharovData F :=
    { B := fun _ => Fin 0 → F
      Hmot := H
      d := fun _ _ => 0
      d_sq := by intros; rfl
      hmot_anchor := ⟨{
        toFun := fun x => x.1 ⟨rfl, rfl⟩
        invFun := fun y => (fun _ => y, 0)
        left_inv := by
          intro x
          apply Prod.ext
          · funext p
            rfl
          · funext p
            exact absurd p.down.1 (by decide)
        right_inv := fun _ => rfl
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }⟩
      hmot_vanish_low := fun n i hi => van n i (.inl hi)
      hmot_vanish_high := fun n i hi => van n i (.inr hi) }
  obtain ⟨e⟩ := h F D 2 1
  let y : H 2 1 := (0, fun _ => 1)
  obtain ⟨x, hx⟩ := e.surjective y
  have hb : Subsingleton (D.B (1 + 1 : ℤ).toNat) :=
    inferInstanceAs (Subsingleton (Fin 0 → F))
  have ht : Subsingleton (gonchTerm F D.B 2 (1 + 1)) := by
    unfold gonchTerm
    infer_instance
  have hz : x = 0 := by
    unfold homologyAt at x ⊢
    exact Subsingleton.elim _ _
  rw [hz, map_zero] at hx
  exact zero_ne_one (α := ℚ)
    (congrArg (fun z : H 2 1 => (z.2 ⟨rfl, rfl⟩).down) hx)
