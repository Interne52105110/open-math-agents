import OMAStatements.S_mo_331197
import Mathlib

/-!
On the image choose the unique prescribed lift, and elsewhere choose
any preimage. Factor each map through a sum to obtain the converses.
-/

open OMA.S_mo_331197 in
theorem OMA.solution : type_of% @OMA.S_mo_331197.main := by
  classical
  have lift (A B X Y : Type) (i : A → B) (p : X → Y) (hi : Function.Injective i)
      (hp : Function.Surjective p) : HasLLP i p := by
    intro u v h
    have ex (b : B) : ∃ x, p x = v b ∧ ∀ a, i a = b → x = u a := by
      by_cases hb : ∃ a, i a = b
      · obtain ⟨a, rfl⟩ := hb
        exact ⟨u a, congrFun h a, fun a' ha => congrArg u (hi ha).symm⟩
      · obtain ⟨x, hx⟩ := hp (v b)
        exact ⟨x, hx, fun a ha => (hb ⟨a, ha⟩).elim⟩
    choose l hl using ex
    exact ⟨l, funext fun a => (hl _).2 a rfl, funext fun b => (hl b).1⟩
  have fac (X Y : Type) (f : X → Y) : ∃ (Z : Type) (i : X → Z) (p : Z → Y),
      Function.Injective i ∧ Function.Surjective p ∧ p ∘ i = f :=
    ⟨X ⊕ Y, Sum.inl, Sum.elim f id, Sum.inl_injective, fun y => ⟨Sum.inr y, rfl⟩, rfl⟩
  refine ⟨?_, ?_, fac⟩
  · intro A B i
    refine ⟨fun hi X Y p hp => lift A B X Y i p hi hp, ?_⟩
    intro h
    obtain ⟨Z, j, p, hj, hp, e⟩ := fac A B i
    obtain ⟨l, hl, _⟩ := h Z B p hp j id e
    rw [← hl] at hj
    exact fun _ _ he => hj (congrArg l he)
  · intro X Y p
    refine ⟨fun hp A B i hi => lift A B X Y i p hi hp, ?_⟩
    intro h
    obtain ⟨Z, i, q, hi, hq, e⟩ := fac X Y p
    obtain ⟨l, _, hl⟩ := h X Z i hi id q e.symm
    rw [← hl] at hq
    intro y
    obtain ⟨z, hz⟩ := hq y
    exact ⟨l z, hz⟩
