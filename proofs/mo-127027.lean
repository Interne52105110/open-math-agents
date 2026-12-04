import OMAStatements.S_mo_127027
import Mathlib

/-!
The statement is false. Take `X = Y = {0}`. With `Z` the whole set and both maps the identity the
two pullbacks agree, so the hypothesis holds. But with `W` the whole set, `t` the identity and `s`
the transposition of `0` and `1`, the pullbacks have exceptional coefficients `1` and `0` at the
index `0`, so they differ.
-/

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_127027.main) := by
  intro h
  have h1 := h {0} {0}
    ⟨Finset.univ, ⟨1, fun _ _ => Finset.mem_univ _⟩, ⟨1, fun _ _ => Finset.mem_univ _⟩, rfl⟩
    Finset.univ ⟨1, fun _ _ => Finset.mem_univ _⟩
    ⟨Equiv.swap 0 1, fun _ _ => Finset.mem_univ _⟩
  have h2 := congrFun (congrArg Prod.snd h1) 0
  revert h2
  decide
