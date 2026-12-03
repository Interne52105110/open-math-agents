import OMAStatements.S_mo_247822
import Mathlib

/-!
If S has two distinct elements, the cardinals of the X n would form a strictly decreasing
sequence by Cantor's theorem, which is impossible since cardinals are well-founded.
If S is a singleton, take X n = PUnit; if S is empty, take X n to be a point for even n and
empty for odd n.
-/

theorem OMA.solution : type_of% @OMA.S_mo_247822.main := by
  intro S
  constructor
  · rintro ⟨X, hX⟩
    by_contra hS
    have hnt : Nontrivial S := not_subsingleton_iff_nontrivial.mp hS
    have h2 : (2 : Cardinal) ≤ Cardinal.mk S := Cardinal.two_le_iff.mpr (exists_pair_ne S)
    have strict : ∀ n, Cardinal.mk (X (n+1)) < Cardinal.mk (X n) := by
      intro n
      obtain ⟨e⟩ := hX n
      rw [Cardinal.mk_congr e, ← Cardinal.power_def]
      exact lt_of_lt_of_le (Cardinal.cantor _) (Cardinal.power_le_power_right h2)
    obtain ⟨_, ⟨n0, rfl⟩, hmin⟩ :=
      Cardinal.lt_wf.has_min (Set.range fun n => Cardinal.mk (X n)) ⟨_, 0, rfl⟩
    exact hmin _ ⟨n0 + 1, rfl⟩ (strict n0)
  · intro hS
    by_cases hne : Nonempty S
    · obtain ⟨s⟩ := hne
      have : Unique S := uniqueOfSubsingleton s
      exact ⟨fun _ => PUnit.{_+1}, fun _ => ⟨Equiv.ofUnique _ _⟩⟩
    · have : IsEmpty S := not_nonempty_iff.mp hne
      refine ⟨fun n => {_x : PUnit.{_+1} // Even n}, fun n => ?_⟩
      by_cases he : Even n
      · have hodd : ¬ Even (n+1) := fun h => (Nat.even_add_one.mp h) he
        exact ⟨{ toFun := fun _ y => (hodd y.2).elim
                 invFun := fun _ => ⟨PUnit.unit, he⟩
                 left_inv := fun _ => Subsingleton.elim _ _
                 right_inv := fun _ => funext fun y => (hodd y.2).elim }⟩
      · have h1 : Even (n+1) := Nat.even_add_one.mpr he
        exact ⟨{ toFun := fun x => (he x.2).elim
                 invFun := fun f => (IsEmpty.false (f ⟨PUnit.unit, h1⟩)).elim
                 left_inv := fun x => (he x.2).elim
                 right_inv := fun f => (IsEmpty.false (f ⟨PUnit.unit, h1⟩)).elim }⟩
