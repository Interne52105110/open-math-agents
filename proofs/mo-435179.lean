import OMAStatements.S_mo_435179
import Mathlib

/-!
(⇐) By induction on the list: if x ⊓ (u ⊔ uᶜ) ⊓ D ≤ w then x ⊓ D lies below uᶜ ⇨ w and
uᶜᶜ ⇨ w (since uᶜᶜ = u), hence below w; at the end v ⊓ ⊤ ≤ w.
(⇒) For a given a, put X = (aᶜ ⇨ w) ⊓ (aᶜᶜ ⇨ w) and v = w ⊔ X with the regular list [aᶜ]:
distributivity gives v ⊓ (aᶜ ⊔ aᶜᶜ) = w ⊓ (aᶜ ⊔ aᶜᶜ), so v = w and X ≤ w.
-/

theorem OMA.solution : type_of% @OMA.S_mo_435179.main := by
  intro L _ w
  constructor
  · intro hD a
    have hXw1 : (aᶜ ⇨ w) ⊓ (aᶜᶜ ⇨ w) ⊓ aᶜ ≤ w := le_himp_iff.1 inf_le_left
    have hXw2 : (aᶜ ⇨ w) ⊓ (aᶜᶜ ⇨ w) ⊓ aᶜᶜ ≤ w := le_himp_iff.1 inf_le_right
    have hreg : ∀ u ∈ [aᶜ], uᶜᶜ = u := by
      intro u hu
      rw [List.mem_singleton.1 hu]
      exact compl_compl_compl a
    have heq : (w ⊔ (aᶜ ⇨ w) ⊓ (aᶜᶜ ⇨ w)) ⊓
        [aᶜ].foldr (fun u d => (u ⊔ uᶜ) ⊓ d) ⊤ =
        w ⊓ [aᶜ].foldr (fun u d => (u ⊔ uᶜ) ⊓ d) ⊤ := by
      simp only [List.foldr_cons, List.foldr_nil, inf_top_eq]
      apply le_antisymm
      · apply le_inf _ inf_le_right
        rw [inf_sup_right, inf_sup_left ((aᶜ ⇨ w) ⊓ (aᶜᶜ ⇨ w))]
        exact sup_le inf_le_left (sup_le hXw1 hXw2)
      · exact inf_le_inf_right _ le_sup_left
    have hv := hD (w ⊔ (aᶜ ⇨ w) ⊓ (aᶜᶜ ⇨ w)) le_sup_left ⟨[aᶜ], hreg, heq⟩
    have h5 : (aᶜ ⇨ w) ⊓ (aᶜᶜ ⇨ w) ≤ w ⊔ (aᶜ ⇨ w) ⊓ (aᶜᶜ ⇨ w) := le_sup_right
    exact h5.trans hv.le
  · rintro H v hwv ⟨us, hus, heq⟩
    have key : ∀ us : List L, (∀ u ∈ us, uᶜᶜ = u) → ∀ x : L,
        x ⊓ us.foldr (fun u d => (u ⊔ uᶜ) ⊓ d) ⊤ ≤ w → x ≤ w := by
      intro us
      induction us with
      | nil =>
        intro _ x hx
        rw [List.foldr_nil, inf_top_eq] at hx
        exact hx
      | cons u D ih =>
        intro hreg x hx
        simp only [List.foldr_cons] at hx
        apply ih (fun u' hu' => hreg u' (List.mem_cons_of_mem _ hu'))
        generalize List.foldr (fun u d => (u ⊔ uᶜ) ⊓ d) ⊤ D = F at hx ⊢
        have h1 : x ⊓ F ⊓ u ≤ w := le_trans (le_inf (inf_le_left.trans inf_le_left)
          (le_inf (inf_le_right.trans le_sup_left) (inf_le_left.trans inf_le_right))) hx
        have h2 : x ⊓ F ⊓ uᶜ ≤ w := le_trans (le_inf (inf_le_left.trans inf_le_left)
          (le_inf (inf_le_right.trans le_sup_right) (inf_le_left.trans inf_le_right))) hx
        have h3 := H u
        rw [hreg u (by simp)] at h3
        exact le_trans (le_inf (le_himp_iff.2 h2) (le_himp_iff.2 h1)) h3
    apply le_antisymm _ hwv
    apply key us hus v
    rw [heq]
    exact inf_le_left
