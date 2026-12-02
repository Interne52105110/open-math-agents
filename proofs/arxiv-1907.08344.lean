import OMAStatements.S_arxiv_1907_08344
import Mathlib

/-!
For any two ideals I and J the quotient by their intersection embeds into the product of the
two quotients, and length is monotone under injective linear maps and additive on products.
The hypothesis on the radical is not needed.
-/

theorem OMA.solution : type_of% @OMA.S_arxiv_1907_08344.main := by
  intro R _ _ _ I _ N
  have key : ∀ J : Ideal R,
      Module.length R (R ⧸ (I ⊓ J)) ≤ Module.length R (R ⧸ I) + Module.length R (R ⧸ J) := by
    intro J
    have hker : I ⊓ J = LinearMap.ker ((Submodule.mkQ I).prod (Submodule.mkQ J)) := by
      rw [LinearMap.ker_prod, Submodule.ker_mkQ, Submodule.ker_mkQ]
    have hinj : Function.Injective
        (Submodule.liftQ (I ⊓ J) ((Submodule.mkQ I).prod (Submodule.mkQ J)) (le_of_eq hker)) :=
      LinearMap.ker_eq_bot.mp (Submodule.ker_liftQ_eq_bot' _ _ hker)
    exact (Module.length_le_of_injective _ hinj).trans_eq (Module.length_prod _ _ _)
  exact key _
