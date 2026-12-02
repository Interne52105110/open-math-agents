import OMAStatements.S_arxiv_2109_09215
import Mathlib

/-!
If every sup-irreducible element were sup-prime, decompose a ⊓ (b ⊔ c) as a finite sup of
sup-irreducibles; each of them lies below a and below b or c, hence below (a ⊓ b) ⊔ (a ⊓ c),
so distributivity would hold for a, b, c.
-/

theorem OMA.solution : type_of% @OMA.S_arxiv_2109_09215.main := by
  rintro L _ _ ⟨a, b, c, hne⟩
  let _ : Fintype L := Fintype.ofFinite L
  have : Nonempty L := ⟨a⟩
  let _ : OrderBot L := Fintype.toOrderBot L
  by_contra hcon
  have hp : ∀ p : L, SupIrred p → SupPrime p := by
    intro p hp
    by_contra hnp
    exact hcon ⟨p, hp, hnp⟩
  apply hne
  apply le_antisymm
  · obtain ⟨s, hs, hirr⟩ := exists_supIrred_decomposition (a ⊓ (b ⊔ c))
    rw [← hs]
    refine Finset.sup_le fun p hps => ?_
    have hpx : p ≤ a ⊓ (b ⊔ c) := by
      rw [← hs]
      exact Finset.le_sup (f := id) hps
    have hpa : p ≤ a := le_trans hpx inf_le_left
    have hpbc : p ≤ b ⊔ c := le_trans hpx inf_le_right
    rcases (hp p (hirr hps)).2 hpbc with h | h
    · exact le_sup_of_le_left (le_inf hpa h)
    · exact le_sup_of_le_right (le_inf hpa h)
  · exact le_inf (sup_le inf_le_left inf_le_left) (sup_le_sup inf_le_right inf_le_right)
