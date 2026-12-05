import OMAStatements.S_mo_481208
import Mathlib

/-!
Extend `f` by zero outside `A`. Its graph over the whole space is the union of the graph of `f`
on `A` and of `Aᶜ × {0}`, hence definable. Apply the closed case to the whole space with the
adapted family `insert A U`, then keep only the source strata contained in `A`.
-/

theorem OMA.solution : type_of% @OMA.S_mo_481208.main := by
  intro m n DX DY DG huniv hGX hcompl hunion P W Q V M hclosed A f U T hG hU hUX hT hTY
  classical
  obtain ⟨F, hF⟩ : ∃ F : OMA.S_mo_481208.Space m → OMA.S_mo_481208.Space n,
      ∀ x, F x = if x ∈ A then f x else 0 := ⟨_, fun _ => rfl⟩
  have hgraph : OMA.S_mo_481208.GraphOn F Set.univ =
      OMA.S_mo_481208.GraphOn f A ∪ Aᶜ ×ˢ ({0} : Set (OMA.S_mo_481208.Space n)) := by
    ext p
    constructor
    · intro hp
      obtain ⟨-, hp⟩ : p.1 ∈ Set.univ ∧ p.2 = F p.1 := hp
      by_cases h : p.1 ∈ A
      · left
        show p.1 ∈ A ∧ p.2 = f p.1
        exact ⟨h, by rw [hp, hF, if_pos h]⟩
      · right
        exact Set.mem_prod.mpr ⟨h, Set.mem_singleton_iff.mpr (by rw [hp, hF, if_neg h])⟩
    · intro hp
      rcases hp with hp | hp
      · obtain ⟨h, hp⟩ : p.1 ∈ A ∧ p.2 = f p.1 := hp
        show p.1 ∈ Set.univ ∧ p.2 = F p.1
        exact ⟨Set.mem_univ _, by rw [hp, hF, if_pos h]⟩
      · obtain ⟨h, hp⟩ := Set.mem_prod.mp hp
        show p.1 ∈ Set.univ ∧ p.2 = F p.1
        exact ⟨Set.mem_univ _, by rw [Set.mem_singleton_iff.mp hp, hF, if_neg h]⟩
  have hDXA : DX A := hGX A f hG
  have hDGF : DG (OMA.S_mo_481208.GraphOn F Set.univ) := by
    rw [hgraph]
    exact hunion _ _ hG (hcompl A hDXA)
  obtain ⟨C, D, ⟨hCfin, hCcover, hCP, hCW, hCad⟩, hD, hmap⟩ :=
    hclosed Set.univ F (insert A U) T isClosed_univ huniv hDGF (hU.insert A)
      (by
        intro a ha
        rcases Set.mem_insert_iff.mp ha with rfl | ha
        · exact hDXA
        · exact hUX a ha) hT hTY
  unfold OMA.S_mo_481208.HasStrat OMA.S_mo_481208.Strat
  refine ⟨{s | s ∈ C ∧ s ⊆ A}, D, ⟨?_, ?_, ?_, ?_, ?_⟩, hD, ?_⟩
  · exact hCfin.subset (fun s hs => hs.1)
  · apply Set.Subset.antisymm
    · rintro x ⟨s, ⟨-, hsA⟩, hxs⟩
      exact hsA hxs
    · intro x hx
      have hx' : x ∈ ⋃₀ C := by
        rw [hCcover]
        exact Set.mem_univ x
      obtain ⟨s, hsC, hxs⟩ := hx'
      rcases hCad s hsC A (Set.mem_insert A U) with hsub | hdis
      · exact Set.mem_sUnion.mpr ⟨s, show s ∈ C ∧ s ⊆ A from ⟨hsC, hsub⟩, hxs⟩
      · exact absurd hx (Set.disjoint_left.mp hdis hxs)
  · exact fun s hs => hCP s hs.1
  · exact fun s hs t ht hne => hCW s hs.1 t ht.1 hne
  · exact fun s hs a ha => hCad s hs.1 a (Set.mem_insert_of_mem A ha)
  · intro s hs
    obtain ⟨t, htD, hM⟩ := hmap s hs.1
    refine ⟨t, htD, ?_⟩
    have e : OMA.S_mo_481208.GraphOn F s = OMA.S_mo_481208.GraphOn f s := by
      ext p
      show p.1 ∈ s ∧ p.2 = F p.1 ↔ p.1 ∈ s ∧ p.2 = f p.1
      constructor <;> rintro ⟨hp, h2⟩ <;> refine ⟨hp, ?_⟩ <;> rw [h2, hF, if_pos (hs.2 hp)]
    rw [← e]
    exact hM
