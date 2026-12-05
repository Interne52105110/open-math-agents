import OMAStatements.S_mo_472522
import Mathlib

/-!
Limits along the punctured neighbourhood of 0 are unique (T2), and points of Y are fixed, so a
point of Y lies in the plus-set of a subset of Y exactly when it belongs to it. This gives the
characterisation of a split; for closed nonempty A, B the split would make A clopen in the
connected space Y, which is impossible.
-/

open Filter Topology in
theorem OMA.solution : type_of% @OMA.S_mo_472522.main := by
  intro X _ _ orbit Y hY hfix A B split
  have hU : ∀ (x y₁ y₂ : X), Tendsto (fun t => orbit t x) (𝓝[≠] (0 : ℂ)) (𝓝 y₁) →
      Tendsto (fun t => orbit t x) (𝓝[≠] (0 : ℂ)) (𝓝 y₂) → y₁ = y₂ :=
    fun _ _ _ h1 h2 => tendsto_nhds_unique h1 h2
  have hF : ∀ y ∈ Y, Tendsto (fun t => orbit t y) (𝓝[≠] (0 : ℂ)) (𝓝 y) := by
    intro y hy
    refine tendsto_const_nhds.congr' ?_
    exact (eventually_mem_nhdsWithin).mono fun t ht => (hfix y hy t ht).symm
  have hmem : ∀ (C : Set Y) (y : Y),
      (y : X) ∈ OMA.S_mo_472522.plus orbit (Subtype.val '' C) ↔ y ∈ C := by
    intro C y
    constructor
    · rintro ⟨z, ⟨c, hc, rfl⟩, hz⟩
      have hcy : c = y := Subtype.ext (hU _ _ _ hz (hF y y.2))
      rw [← hcy]
      exact hc
    · intro h
      exact ⟨y, ⟨y, h, rfl⟩, hF y y.2⟩
  have hsub : ∀ C : Set Y, OMA.S_mo_472522.plus orbit (Subtype.val '' C) ⊆
      OMA.S_mo_472522.plus orbit Y := by
    rintro C x ⟨z, ⟨c, _, rfl⟩, h⟩
    exact ⟨c, c.2, h⟩
  have h1 : (OMA.S_mo_472522.plus orbit Y = OMA.S_mo_472522.plus orbit (Subtype.val '' A) ∪
      OMA.S_mo_472522.plus orbit (Subtype.val '' B) ∧
      Disjoint (OMA.S_mo_472522.plus orbit (Subtype.val '' A))
        (OMA.S_mo_472522.plus orbit (Subtype.val '' B))) ↔ A ∪ B = Set.univ ∧ Disjoint A B := by
    constructor
    · rintro ⟨heq, hdis⟩
      refine ⟨Set.eq_univ_of_forall fun y => ?_, Set.disjoint_left.mpr fun y hA hB => ?_⟩
      · have hy : (y : X) ∈ OMA.S_mo_472522.plus orbit Y := ⟨y, y.2, hF y y.2⟩
        rw [heq] at hy
        rcases hy with h | h
        · exact Or.inl ((hmem A y).mp h)
        · exact Or.inr ((hmem B y).mp h)
      · exact Set.disjoint_left.mp hdis ((hmem A y).mpr hA) ((hmem B y).mpr hB)
    · rintro ⟨hun, hdis⟩
      refine ⟨Set.ext fun x => ⟨?_, ?_⟩, Set.disjoint_left.mpr ?_⟩
      · rintro ⟨y, hy, hlim⟩
        rcases Set.eq_univ_iff_forall.mp hun ⟨y, hy⟩ with h | h
        · exact Or.inl ⟨y, ⟨⟨y, hy⟩, h, rfl⟩, hlim⟩
        · exact Or.inr ⟨y, ⟨⟨y, hy⟩, h, rfl⟩, hlim⟩
      · rintro (h | h)
        · exact hsub A h
        · exact hsub B h
      · rintro x ⟨_, ⟨a, ha, rfl⟩, hla⟩ ⟨_, ⟨b, hb, rfl⟩, hlb⟩
        have hab : a = b := Subtype.ext (hU _ _ _ hla hlb)
        rw [← hab] at hb
        exact Set.disjoint_left.mp hdis ha hb
  refine ⟨h1, fun hAc hBc hAn hBn hs => ?_⟩
  obtain ⟨hun, hdis⟩ := h1.mp hs
  have hcompl : Aᶜ = B := Set.ext fun y =>
    ⟨fun h => (Set.eq_univ_iff_forall.mp hun y).resolve_left h,
      fun h hA => Set.disjoint_left.mp hdis hA h⟩
  have hAopen : IsOpen A := by
    rw [← isClosed_compl_iff, hcompl]
    exact hBc
  have hc : ConnectedSpace Y := isConnected_iff_connectedSpace.mp hY
  rcases (@isClopen_iff Y _ hc.toPreconnectedSpace A).mp ⟨hAc, hAopen⟩ with h | h
  · rw [h] at hAn
    exact Set.not_nonempty_empty hAn
  · obtain ⟨b, hb⟩ := hBn
    exact Set.disjoint_left.mp hdis (h ▸ Set.mem_univ b) hb
