import OMAStatements.S_mo_446042
import Mathlib

/-!
Finiteness: for each `g` the admissible values `u` with `u ^ n = ∏ h, α g h` embed into the finite
set of complex `n`-th roots of that product, and the candidate set is the product of these finite
sets. Equivalence: if `α g h = b g * b h / b (g * h)`, taking the product over `h` and reindexing
`h ↦ g * h` gives `∏ h, α g h = b g ^ n`, so `b` itself lies in the candidate set.
-/

theorem OMA.solution : type_of% @OMA.S_mo_446042.main := by
  intro G _ _ α _
  have hn : 0 < Fintype.card G := Fintype.card_pos
  refine ⟨?_, ?_⟩
  · have hT : ∀ g : G, {u : ℂˣ | u ^ Fintype.card G = ∏ h, α g h}.Finite := by
      intro g
      have hfin : ((Polynomial.nthRootsFinset (Fintype.card G)
          ((∏ h, α g h : ℂˣ) : ℂ)) : Set ℂ).Finite := Finset.finite_toSet _
      refine (hfin.preimage (fun _ _ _ _ h => Units.ext h)).subset ?_
      intro u hu
      have hu' : u ^ Fintype.card G = ∏ h, α g h := hu
      rw [Set.mem_preimage, Finset.mem_coe, Polynomial.mem_nthRootsFinset hn,
        ← Units.val_pow_eq_pow_val, hu']
    have key := Set.Finite.pi' (t := fun g => {u : ℂˣ | u ^ Fintype.card G = ∏ h, α g h}) hT
    exact key
  · constructor
    · rintro ⟨b, hb⟩
      refine ⟨b, ?_, hb⟩
      intro g
      show b g ^ Fintype.card G = ∏ h, α g h
      simp only [hb g]
      rw [Finset.prod_div_distrib, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
        show (∏ h, b (g * h)) = ∏ h, b h from Equiv.prod_comp (Equiv.mulLeft g) b,
        mul_div_cancel_right]
    · rintro ⟨b, -, hb⟩
      exact ⟨b, hb⟩
