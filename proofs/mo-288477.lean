import OMAStatements.S_mo_288477
import Mathlib

/-!
Equal tables give an isomorphism (transport the multiplication along the two numberings), and an
isomorphism transports every table of one group to a table of the other, so the finite sets of tables,
hence their least elements and the unary encodings, agree. Conversely equal strings give equal codes,
hence equal least tables, which are tables of both groups.
-/

theorem OMA.solution : type_of% @OMA.S_mo_288477.main := by
  have K : ∀ (G H : Type) [Group G] [Fintype G] [DecidableEq G] [Group H] [Fintype H]
      [DecidableEq H] (n m : ℕ) (e : Fin n ≃ G) (e' : Fin m ≃ H),
      OMA.S_mo_288477.table G e = OMA.S_mo_288477.table H e' → Nonempty (G ≃* H) := by
    intro G H _ _ _ _ _ _ n m e e' h
    unfold OMA.S_mo_288477.table at h
    have hn := congrArg List.length h
    simp only [List.length_ofFn] at hn
    subst hn
    have hij : ∀ i j, e.symm (e i * e j) = e'.symm (e' i * e' j) := by
      intro i j
      have h1 := congrFun (List.ofFn_injective h) i
      have h2 := congrFun (List.ofFn_injective h1) j
      exact Fin.ext h2
    refine ⟨MulEquiv.mk (e.symm.trans e') ?_⟩
    intro a b
    obtain ⟨i, rfl⟩ := e.surjective a
    obtain ⟨j, rfl⟩ := e.surjective b
    show e' (e.symm (e i * e j)) = e' (e.symm (e i)) * e' (e.symm (e j))
    simp only [Equiv.symm_apply_apply]
    rw [hij, Equiv.apply_symm_apply]
  have C : ∀ (H : Type) [Group H] [Fintype H] [DecidableEq H] (n m : ℕ) (h : n = m)
      (e : Fin n ≃ H),
      OMA.S_mo_288477.table H ((finCongr h.symm).trans e) = OMA.S_mo_288477.table H e := by
    intro H _ _ _ n m h e
    subst h
    rfl
  have L : ∀ (G H : Type) [Group G] [Fintype G] [DecidableEq G] [Group H] [Fintype H]
      [DecidableEq H] (n : ℕ) (e : Fin n ≃ G) (φ : G ≃* H),
      OMA.S_mo_288477.table H (e.trans φ.toEquiv) = OMA.S_mo_288477.table G e := by
    intro G H _ _ _ _ _ _ n e φ
    have hx : ∀ i j : Fin n, (e.trans φ.toEquiv).symm ((e.trans φ.toEquiv) i * (e.trans φ.toEquiv) j)
        = e.symm (e i * e j) := by
      intro i j
      show e.symm (φ.symm (φ (e i) * φ (e j))) = e.symm (e i * e j)
      rw [← map_mul, MulEquiv.symm_apply_apply]
    unfold OMA.S_mo_288477.table
    simp only [hx]
  have M : ∀ (G : Type) [Group G] [Fintype G] [DecidableEq G],
      ∃ e : Fin (Fintype.card G) ≃ G, OMA.S_mo_288477.least G = OMA.S_mo_288477.table G e := by
    intro G _ _ _
    have hne : (OMA.S_mo_288477.tables G).Nonempty :=
      ⟨OMA.S_mo_288477.table G (Fintype.equivFin G).symm,
        Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩
    obtain ⟨e, _, he⟩ := Finset.mem_image.mp (Finset.min'_mem _ hne)
    refine ⟨e, ?_⟩
    unfold OMA.S_mo_288477.least
    rw [dif_pos hne]
    exact he.symm
  have hl : ∀ s t : Finset (List (List ℕ)), s = t →
      (if h : s.Nonempty then s.min' h else []) = (if h : t.Nonempty then t.min' h else []) := by
    rintro s t rfl
    rfl
  intro G H _ _ _ _ _ _
  constructor
  · intro h
    have h2 := String.ofList_injective h
    have h1 := congrArg List.length h2
    rw [List.length_replicate, List.length_replicate] at h1
    have h3 := Encodable.encode_injective h1
    obtain ⟨e, he⟩ := M G
    obtain ⟨e', he'⟩ := M H
    exact K G H _ _ e e' (he.symm.trans (h3.trans he'))
  · rintro ⟨φ⟩
    have hc : Fintype.card G = Fintype.card H := Fintype.card_congr φ.toEquiv
    have ht : OMA.S_mo_288477.tables G = OMA.S_mo_288477.tables H := by
      ext t
      constructor
      · intro hmem
        obtain ⟨e, _, rfl⟩ := Finset.mem_image.mp hmem
        exact Finset.mem_image.mpr ⟨(finCongr hc.symm).trans (e.trans φ.toEquiv),
          Finset.mem_univ _, (C H _ _ hc (e.trans φ.toEquiv)).trans (L G H _ e φ)⟩
      · intro hmem
        obtain ⟨e, _, rfl⟩ := Finset.mem_image.mp hmem
        exact Finset.mem_image.mpr ⟨(finCongr hc).trans (e.trans φ.symm.toEquiv),
          Finset.mem_univ _, (C G _ _ hc.symm (e.trans φ.symm.toEquiv)).trans (L H G _ e φ.symm)⟩
    have hlG : OMA.S_mo_288477.least G = OMA.S_mo_288477.least H := hl _ _ ht
    unfold OMA.S_mo_288477.normalForm
    rw [hlG]
