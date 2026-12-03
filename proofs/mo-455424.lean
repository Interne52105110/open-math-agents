import OMAStatements.S_mo_455424
import Mathlib

/-!
Forward: specialise the functor laws at the object nat; a point of X is the image of the unique
point under the map induced by a constant. Backward: constants act as constants (by surjectivity
of the pairing), so the functor is forced on maps out of the singleton, and the explicit
definition by cases on the objects satisfies the laws.
-/

open OMA.S_mo_455424 in
theorem OMA.solution : type_of% @OMA.S_mo_455424.main := by
  intro X act
  constructor
  · rintro ⟨F, ⟨hP, hF⟩, -⟩
    obtain ⟨h1, h2, h3⟩ : _ ∧ _ ∧ _ := hP
    refine ⟨⟨(@F .unit .nat (fun _ => (0:ℕ)) () : X)⟩, ?_, ?_, ?_⟩
    · rw [← hF]; exact h1 .nat
    · intro f g; rw [← hF]; exact h2 .nat .nat .nat f g
    · rw [← hF]; exact h3
  · rintro ⟨⟨x₀⟩, h1, hm, hb⟩
    have key : ∀ (n : ℕ) (x y : X), act (fun _ => n) x = act (fun _ => n) y := by
      intro n x y
      obtain ⟨z, hz⟩ := hb.2 (x, y)
      simp only [Prod.mk.injEq] at hz
      rw [← hz.1, ← hz.2]
      show (act (fun _ => n) ∘ act fstCode) z = (act (fun _ => n) ∘ act sndCode) z
      rw [← hm, ← hm]
      rfl
    obtain ⟨F, huu, hnu, hun, hnn⟩ : ∃ F : Maps X,
        (∀ f : Unit → Unit, @F .unit .unit f = id) ∧
        (∀ f : ℕ → Unit, @F .nat .unit f = fun _ => ()) ∧
        (∀ f : Unit → ℕ, @F .unit .nat f = fun _ => act (fun _ => f ()) x₀) ∧
        (∀ f : ℕ → ℕ, @F .nat .nat f = act f) :=
      ⟨fun {A B} => match A, B with
        | .unit, .unit => fun _ => id
        | .nat, .unit => fun _ _ => ()
        | .unit, .nat => fun f _ => act (fun _ => f ()) x₀
        | .nat, .nat => fun f => act f,
        fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl⟩
    have hFeq : @F .nat .nat = act := funext hnn
    have hPF : ProductFunctor @F := by
      unfold ProductFunctor
      refine ⟨?_, ?_, ?_⟩
      · intro A
        cases A
        · exact huu id
        · rw [hFeq]; exact h1
      · intro A B C f g
        cases A <;> cases B <;> cases C <;> funext x
        · exact Subsingleton.elim (α := Unit) _ _
        · rw [hun, hun, huu]; rfl
        · exact Subsingleton.elim (α := Unit) _ _
        · rw [hun, hFeq, hun]
          exact congrFun (hm (fun _ => f ()) g) x₀
        · exact Subsingleton.elim (α := Unit) _ _
        · rw [hFeq, hun, hnu]
          exact key (g ()) x x₀
        · exact Subsingleton.elim (α := Unit) _ _
        · rw [hFeq]
          exact congrFun (hm f g) x
      · rw [hFeq]; exact hb
    refine ⟨@F, ⟨hPF, hFeq⟩, ?_⟩
    rintro G ⟨hP, hG⟩
    obtain ⟨-, g2, -⟩ : _ ∧ _ ∧ _ := hP
    funext A B f
    cases A <;> cases B
    · funext x; exact Subsingleton.elim (α := Unit) _ _
    · funext u
      rw [hun]
      have hc : @G .unit .nat ((fun _ : ℕ => f ()) ∘ fun _ : Unit => (0:ℕ)) u =
          @G .nat .nat (fun _ => f ()) (@G .unit .nat (fun _ => (0:ℕ)) u) :=
        congrFun (g2 .unit .nat .nat (fun _ => (0:ℕ)) (fun _ => f ())) u
      rw [hG] at hc
      exact hc.trans (key (f ()) _ x₀)
    · funext x; exact Subsingleton.elim (α := Unit) _ _
    · rw [hG, hFeq]
