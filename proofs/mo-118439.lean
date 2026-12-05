import OMAStatements.S_mo_118439
import Mathlib

/-!
Take psi H = 1 + cliqueNum H when H is isomorphic to a clone graph, and 0 otherwise.
It is an isomorphism invariant, and on clone graphs the clique number is that of the base graph
(homomorphisms both ways). Clone graphs have an even number of vertices, so if psi G is nonzero
then every vertex-deleted graph has an odd number of vertices and psi vanishes on all of them.
-/

theorem OMA.solution : type_of% @OMA.S_mo_118439.main := by
  classical
  have homle : ∀ {X Y : Type} (H : SimpleGraph X) (K : SimpleGraph Y) (_ : H →g K) (n : ℕ),
      (∃ s, H.IsNClique n s) → ∃ t, K.IsNClique n t := by
    intro X Y H K f n ⟨s, hs⟩
    have hinj : Set.InjOn f (s : Set X) := by
      intro a ha b hb hab
      by_contra hne
      exact (f.map_adj (hs.isClique ha hb hne)).ne hab
    refine ⟨s.image f, ⟨?_, ?_⟩⟩
    · intro x hx y hy hxy
      rw [Finset.coe_image] at hx hy
      obtain ⟨a, ha, rfl⟩ := hx
      obtain ⟨b, hb, rfl⟩ := hy
      exact f.map_adj (hs.isClique ha hb (fun h => hxy (h ▸ rfl)))
    · rw [Finset.card_image_of_injOn hinj, hs.card_eq]
  have cneq : ∀ {X Y : Type} (H : SimpleGraph X) (K : SimpleGraph Y), (H →g K) → (K →g H) →
      H.cliqueNum = K.cliqueNum := by
    intro X Y H K f g
    unfold SimpleGraph.cliqueNum
    congr 1
    ext n
    exact ⟨homle H K f n, homle K H g n⟩
  have hiff : ∀ {X Y : Type} (H : SimpleGraph X) (K : SimpleGraph Y), (H ≃g K) →
      ((∃ (W : Type) (_ : Fintype W) (G' : SimpleGraph W),
          Nonempty (H ≃g OMA.S_mo_118439.clones G')) ↔
        (∃ (W : Type) (_ : Fintype W) (G' : SimpleGraph W),
          Nonempty (K ≃g OMA.S_mo_118439.clones G'))) := by
    intro X Y H K e
    constructor
    · rintro ⟨W, hW, G', ⟨i⟩⟩
      exact ⟨W, hW, G', ⟨e.symm.trans i⟩⟩
    · rintro ⟨W, hW, G', ⟨i⟩⟩
      exact ⟨W, hW, G', ⟨e.trans i⟩⟩
  have hev : ∀ {X : Type} [Fintype X] (H : SimpleGraph X),
      (∃ (W : Type) (_ : Fintype W) (G' : SimpleGraph W),
          Nonempty (H ≃g OMA.S_mo_118439.clones G')) → Even (Fintype.card X) := by
    intro X _ H ⟨W, _, G', ⟨i⟩⟩
    have h1 := Fintype.card_congr i.toEquiv
    rw [Fintype.card_prod, Fintype.card_bool] at h1
    exact ⟨Fintype.card W, by omega⟩
  obtain ⟨ψ, hψ⟩ : ∃ ψ : OMA.S_mo_118439.Inv, ∀ {X : Type} [Fintype X] (H : SimpleGraph X),
      ψ H = if (∃ (W : Type) (_ : Fintype W) (G' : SimpleGraph W),
          Nonempty (H ≃g OMA.S_mo_118439.clones G')) then 1 + (H.cliqueNum : ℚ) else 0 :=
    ⟨@fun X _ H => if (∃ (W : Type) (_ : Fintype W) (G' : SimpleGraph W),
          Nonempty (H ≃g OMA.S_mo_118439.clones G')) then 1 + (H.cliqueNum : ℚ) else 0,
      fun _ => rfl⟩
  have hnn0 : ∀ {X : Type} [Fintype X] (H : SimpleGraph X), 0 ≤ ψ H := by
    intro X _ H
    rw [hψ H]
    split_ifs
    · positivity
    · exact le_rfl
  refine ⟨ψ, ?_, ?_, ?_⟩
  · intro V W _ _ G H e
    beta_reduce
    rw [hψ G, hψ H, cneq G H e.toHom e.symm.toHom]
    exact if_congr (hiff G H e) rfl rfl
  · intro V _ G
    beta_reduce
    rw [hψ, if_pos ⟨V, inferInstance, G, ⟨RelIso.refl _⟩⟩,
      cneq (OMA.S_mo_118439.clones G) G ⟨Prod.fst, fun h => h⟩ ⟨fun v => (v, true), fun h => h⟩]
  · intro V _ _ G ⟨u, v, huv⟩
    beta_reduce at huv ⊢
    have hG : ψ G = 0 := by
      rw [hψ G, if_neg]
      intro hCL
      have hE := hev G hCL
      have hpos : 0 < Fintype.card V := Fintype.card_pos_iff.2 ⟨u⟩
      have hz : ∀ w : V, ψ (OMA.S_mo_118439.cardG G w) = 0 := by
        intro w
        rw [hψ, if_neg]
        intro hc
        have h2 := hev _ hc
        rw [Set.card_ne_eq] at h2
        obtain ⟨a, ha⟩ := hE
        obtain ⟨b, hb⟩ := h2
        omega
      exact huv (by rw [hz u, hz v])
    have hsum : 0 < ∑ w : V, ψ (OMA.S_mo_118439.cardG G w) := by
      by_cases h : ψ (OMA.S_mo_118439.cardG G u) = 0
      · have hv : ψ (OMA.S_mo_118439.cardG G v) ≠ 0 := fun h' => huv (h.trans h'.symm)
        exact Finset.sum_pos' (fun _ _ => hnn0 _)
          ⟨v, Finset.mem_univ v, lt_of_le_of_ne (hnn0 _) (Ne.symm hv)⟩
      · exact Finset.sum_pos' (fun _ _ => hnn0 _)
          ⟨u, Finset.mem_univ u, lt_of_le_of_ne (hnn0 _) (Ne.symm h)⟩
    exact ⟨hsum.ne', by rw [hG, zero_div]⟩
