import OMAStatements.S_mo_464544
import Mathlib

/-!
Separate the exact image from a collection. In reverse, send rejected elements to a fixed accepted one when possible. The two-element model has only empty and universal extensions.
-/

open OMA.S_mo_464544 in
theorem OMA.solution : type_of% @OMA.S_mo_464544.main := by
  classical
  have sep : ∀ {U : Type} (r : U → U → Prop), Replacement r → HasEmpty r → Separation r := by
    intro U r rep emp a P
    by_cases h : ∃ x, r x a ∧ P x
    · obtain ⟨z, hz, hp⟩ := h
      let f (x : U) := if P x then x else z
      obtain ⟨b, hb⟩ := rep a (fun x y => y = f x)
        (fun x _ => ⟨f x, rfl, fun _ e => e⟩)
      refine ⟨b, fun y => (hb y).trans ?_⟩
      constructor
      · rintro ⟨x, hx, rfl⟩
        unfold f
        split
        · exact ⟨hx, by assumption⟩
        · exact ⟨hz, hp⟩
      · rintro ⟨hy, hpy⟩
        exact ⟨y, hy, (if_pos hpy).symm⟩
    · obtain ⟨e, he⟩ := emp
      exact ⟨e, fun x => iff_of_false (he x) (fun hx => h ⟨x, hx⟩)⟩
  refine ⟨?_, @sep, ?_⟩
  · intro U r col s a φ h
    obtain ⟨b, hb⟩ := col a φ (fun x hx => (h x hx).exists)
    obtain ⟨c, hc⟩ := s b (fun y => ∃ x, r x a ∧ φ x y)
    refine ⟨c, fun y => (hc y).trans ⟨And.right, fun hy => ⟨?_, hy⟩⟩⟩
    obtain ⟨x, hx, hxy⟩ := hy
    obtain ⟨z, hz, hxz⟩ := hb x hx
    exact (h x hx).unique hxz hxy ▸ hz
  · let r : Bool → Bool → Prop := fun _ b => b = true
    have emp : HasEmpty r := ⟨false, fun _ => Bool.false_ne_true⟩
    have ns : ¬ Separation r := by
      intro s
      obtain ⟨b, hb⟩ := s true (fun x => x = true)
      exact Bool.false_ne_true ((hb false).mp ((hb true).mpr ⟨rfl, rfl⟩)).2
    refine ⟨Bool, r, emp, ?_, ns, fun h => ns (sep r h emp)⟩
    intro a φ h
    refine ⟨true, ?_⟩
    intro x hx
    obtain ⟨y, hy⟩ := h x hx
    exact ⟨y, rfl, hy⟩
