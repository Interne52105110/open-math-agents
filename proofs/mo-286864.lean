import OMAStatements.S_mo_286864
import Mathlib

/-!
Square the generator and project the naturality equation. Over dual numbers,
translate the generator by the scalar infinitesimal and verify multiplication on bits.
-/

open OMA.S_mo_286864 in
theorem OMA.solution : type_of% @OMA.S_mo_286864.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro A g
    have hz (x : A.carrier) : A.mul x A.zero = A.zero := by
      have h := A.left_distrib x A.zero A.zero
      rwa [A.add_self, A.add_self] at h
    have h := g.mul (gen A) (gen A)
    have e : times A (gen A) (gen A) = (A.zero,A.zero) := by
      simp only [times, gen, hz, A.mul_comm A.zero A.one, A.add_self]
    rw [e, g.scalar] at h
    exact congrArg Prod.fst h.symm
  · intro A B u g h he
    have e := he (gen A)
    change h.f (u.f A.zero, u.f A.one) = _ at e
    rw [u.zero, u.one] at e
    exact congrArg Prod.fst e.symm
  · let f : D dualF2Alg → D dualF2Alg := fun x =>
      (⟨x.1.c0, xor x.1.c1 x.2.c0⟩, x.2)
    have hi : ∀ x, f (f x) = x := by
      rintro ⟨⟨a,b⟩,⟨c,d⟩⟩
      cases b <;> cases c <;> rfl
    refine ⟨⟨f,f,hi,hi,?_,?_,?_⟩, ?_⟩
    · rintro ⟨a,b⟩
      cases b <;> rfl
    · rintro ⟨⟨a,b⟩,⟨c,d⟩⟩ ⟨⟨e,g⟩,⟨h,i⟩⟩
      cases b <;> cases c <;> cases g <;> cases h <;> rfl
    · rintro ⟨⟨a,b⟩,⟨c,d⟩⟩ ⟨⟨e,g⟩,⟨h,i⟩⟩
      simp only [f, times, dualF2Alg, Prod.mk.injEq, DualF2.mk.injEq]
      revert a b c d e g h i
      decide +kernel
    · intro he
      exact Bool.noConfusion (congrArg DualF2.c1 he)
