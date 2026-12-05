import OMAStatements.S_mo_271382
import Mathlib

/-!
Lift the given class to a polynomial `z`. Its class modulo `X ^ (n + 1)` lies in the kernel of
the truncation to level `m`, because that truncation sends it to the class of `z` modulo
`X ^ (m + 1)`, which vanishes by the hypothesis on the given class. Its image under the pullback
is the class of `z` modulo `X ^ (m + 3)`, which is the given class.
-/

theorem OMA.solution : type_of% @OMA.S_mo_271382.main := by
  intro m n h y
  obtain ⟨z, hz⟩ := Ideal.Quotient.mk_surjective (I := OMA.S_mo_271382.reln (m + 2)) y.val
  have hy : OMA.S_mo_271382.trunc (Nat.le_add_right m 2) y.val = 0 :=
    RingHom.mem_ker.1 y.property
  rw [← hz, Ideal.Quotient.factor_mk] at hy
  have hmem : Ideal.Quotient.mk (OMA.S_mo_271382.reln n) z ∈
      OMA.S_mo_271382.stuntedK ((Nat.le_add_right m 2).trans h) := by
    rw [RingHom.mem_ker, Ideal.Quotient.factor_mk]
    exact hy
  refine ⟨⟨_, hmem⟩, Subtype.ext ?_⟩
  rw [← hz]
  exact Ideal.Quotient.factor_mk _ _
