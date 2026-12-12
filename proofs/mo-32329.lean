import OMAStatements.S_mo_32329
import Mathlib

/-!
(→) Put the elements of even index in `S₁` and those of odd index in `S₂`.
(←) By induction, `e i ∈ S₁ ↔ Even i`; the last element lies in `S₂`, so `card - 1` is odd.
-/

theorem OMA.solution : type_of% @OMA.S_mo_32329.main := by
  intro S e
  have hmem : ∀ i, e i ∈ S := fun i => Finset.orderEmbOfFin_mem S rfl i
  have hrange : ∀ x ∈ S, ∃ i, e i = x := by
    intro x hx
    have hx' : x ∈ Set.range (S.orderEmbOfFin rfl) := by
      rw [Finset.range_orderEmbOfFin]
      exact hx
    obtain ⟨i, hi⟩ := hx'
    exact ⟨i, hi⟩
  constructor
  · intro hev
    have k1 : ∀ i, e i ∈ (Finset.univ.filter (fun j : Fin S.card => Even j.val)).image e ↔
        Even i.val := by
      intro i
      rw [Finset.mem_image]
      constructor
      · rintro ⟨j, hj, hji⟩
        rw [e.injective hji] at hj
        exact (Finset.mem_filter.mp hj).2
      · intro h
        exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩, rfl⟩
    have k2 : ∀ i, e i ∈ (Finset.univ.filter (fun j : Fin S.card => ¬ Even j.val)).image e ↔
        ¬ Even i.val := by
      intro i
      rw [Finset.mem_image]
      constructor
      · rintro ⟨j, hj, hji⟩
        rw [e.injective hji] at hj
        exact (Finset.mem_filter.mp hj).2
      · intro h
        exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩, rfl⟩
    refine ⟨(Finset.univ.filter (fun j : Fin S.card => Even j.val)).image e,
      (Finset.univ.filter (fun j : Fin S.card => ¬ Even j.val)).image e, ?_, ?_, ?_, ?_, ?_⟩
    · rw [Finset.disjoint_left]
      intro x hx1 hx2
      obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hx1
      exact (k2 i).mp hx2 ((k1 i).mp hx1)
    · ext x
      rw [Finset.mem_union]
      constructor
      · rintro (hx | hx)
        · obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hx
          exact hmem i
        · obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hx
          exact hmem i
      · intro hx
        obtain ⟨i, rfl⟩ := hrange x hx
        by_cases hi : Even i.val
        · exact Or.inl ((k1 i).mpr hi)
        · exact Or.inr ((k2 i).mpr hi)
    · intro h
      exact (k1 _).mpr ⟨0, rfl⟩
    · intro h
      refine (k2 _).mpr ?_
      intro h2
      obtain ⟨m, hm⟩ := hev
      change Even (S.card - 1) at h2
      obtain ⟨m', hm'⟩ := h2
      omega
    · intro i h
      rw [k1, k2, Nat.even_add_one, not_not]
  · rintro ⟨S₁, S₂, hd, hu, h0, hl, halt⟩
    have hS : ∀ i, e i ∈ S₁ ∨ e i ∈ S₂ := by
      intro i
      rw [← Finset.mem_union, hu]
      exact hmem i
    have hnot : ∀ i, e i ∈ S₂ ↔ e i ∉ S₁ := fun i =>
      ⟨fun h2 h1 => Finset.disjoint_left.mp hd h1 h2, fun h => (hS i).resolve_left h⟩
    have ind : ∀ i (h : i < S.card), e ⟨i, h⟩ ∈ S₁ ↔ Even i := by
      intro i
      induction i with
      | zero => intro h; exact ⟨fun _ => ⟨0, rfl⟩, fun _ => h0 h⟩
      | succ i ih =>
        intro h
        have h' : i < S.card := by omega
        rw [Nat.even_add_one, ← ih h', halt i h, hnot, not_not]
    by_cases hn : S.card = 0
    · rw [hn]
      exact ⟨0, rfl⟩
    · have h : 0 < S.card := Nat.pos_of_ne_zero hn
      have hlast := hl h
      rw [hnot, ind] at hlast
      have hev : Even (S.card - 1 + 1) := Nat.even_add_one.mpr hlast
      rwa [Nat.sub_add_cancel h] at hev
