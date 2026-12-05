import OMAStatements.S_mo_393468
import Mathlib

/-!
The common zero set of Q inside the product is contained in the zero set of p, whose
relative size is bounded by Mathlib's Schwartz-Zippel lemma `schwartz_zippel_sup_sum`.
-/

theorem OMA.solution : type_of% @OMA.S_mo_393468.main := by
  intro K _ _ d A Q p hpQ hp
  have hsub : (Fintype.piFinset A).filter (fun x => ∀ q ∈ Q, MvPolynomial.eval x q = 0) ⊆
      (Fintype.piFinset A).filter (fun x => MvPolynomial.eval x p = 0) := by
    intro x hx
    rw [Finset.mem_filter] at hx ⊢
    exact ⟨hx.1, hx.2 p hpQ⟩
  exact le_trans (div_le_div_of_nonneg_right (Nat.cast_le.2 (Finset.card_le_card hsub)) zero_le)
    (MvPolynomial.schwartz_zippel_sup_sum hp A)
