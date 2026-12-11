import OMAStatements.S_mo_232441
import Mathlib

/-!
Everything is elementary point-set topology phrased with closed sets.
* Lifting: if closed sets `C₁, C₂` separate `f⁻¹(S)`, their images under the closed
  surjection `f` separate `S` (a point in both images would have a disconnected fibre).
* Saturation is needed: on `Option Bool` take as closed sets those containing `none`
  only if they are everything; the map to a point has a connected fibre, while
  `{some true, some false}` is disconnected.
* The other parts are pullbacks of separations along continuous maps, and the fact
  that finite sets are closed in a T1 space.
-/

open OMA.S_mo_232441 in
theorem OMA.solution : type_of% @OMA.S_mo_232441.main := by
  have lift : ∀ (X Y : TopSpace) (f : X.Carrier → Y.Carrier),
      IsClosedMap f → IsSurjective f → HasConnectedFibers f →
      ∀ S : Y.Carrier → Prop, IsConnected Y S → IsConnected X (preimage f S) := by
    intro X Y f hcl hsurj hfib S hS C₁ C₂ hC₁ hC₂ hcov hdisj hne₁ hne₂
    refine hS (fun y => ∃ x, C₁ x ∧ f x = y) (fun y => ∃ x, C₂ x ∧ f x = y)
      (hcl C₁ hC₁) (hcl C₂ hC₂) ?_ ?_ ?_ ?_
    · intro y hy
      obtain ⟨x, rfl⟩ := hsurj y
      rcases hcov x hy with h | h
      · exact Or.inl ⟨x, h, rfl⟩
      · exact Or.inr ⟨x, h, rfl⟩
    · rintro y hy ⟨⟨x₁, h₁, rfl⟩, ⟨x₂, h₂, hx₂⟩⟩
      refine hfib (f x₁) C₁ C₂ hC₁ hC₂ ?_ ?_ ⟨x₁, rfl, h₁⟩ ⟨x₂, hx₂, h₂⟩
      · intro x hx
        have hx' : f x = f x₁ := hx
        refine hcov x ?_
        show S (f x)
        rw [hx']
        exact hy
      · intro x hx
        have hx' : f x = f x₁ := hx
        refine hdisj x ?_
        show S (f x)
        rw [hx']
        exact hy
    · obtain ⟨x, hx, hc⟩ := hne₁
      exact ⟨f x, hx, x, hc, rfl⟩
    · obtain ⟨x, hx, hc⟩ := hne₂
      exact ⟨f x, hx, x, hc, rfl⟩
  have pull : ∀ (X Y : TopSpace) (f : X.Carrier → Y.Carrier),
      IsContinuous f → IsSurjective f →
      ∀ S : Y.Carrier → Prop, ¬ IsConnected Y S → ¬ IsConnected X (preimage f S) := by
    intro X Y f hcont hsurj S hS hpre
    apply hS
    intro C₁ C₂ hC₁ hC₂ hcov hdisj hne₁ hne₂
    refine hpre (fun x => C₁ (f x)) (fun x => C₂ (f x)) (hcont C₁ hC₁) (hcont C₂ hC₂)
      (fun x hx => hcov (f x) hx) (fun x hx => hdisj (f x) hx) ?_ ?_
    · obtain ⟨y, hy, hc⟩ := hne₁
      obtain ⟨x, rfl⟩ := hsurj y
      exact ⟨x, hy, hc⟩
    · obtain ⟨y, hy, hc⟩ := hne₂
      obtain ⟨x, rfl⟩ := hsurj y
      exact ⟨x, hy, hc⟩
  have fin : ∀ (Y : TopSpace), IsT1 Y →
      ∀ (l : List Y.Carrier) (y₁ y₂ : Y.Carrier),
        y₁ ∈ l → y₂ ∈ l → y₁ ≠ y₂ → ¬ IsConnected Y (listSet l) := by
    intro Y hT l y₁ y₂ h₁ h₂ hne hconn
    have hcl : ∀ l' : List Y.Carrier, Y.IsClosed (fun x => x ∈ l' ∧ x ≠ y₁) := by
      intro l'
      induction l' with
      | nil =>
        have e : (fun x : Y.Carrier => x ∈ ([] : List Y.Carrier) ∧ x ≠ y₁) =
            fun _ => False := by
          funext x
          apply propext
          constructor
          · rintro ⟨hx, -⟩
            cases hx
          · intro hx
            exact hx.elim
        exact (congrArg Y.IsClosed e).mpr Y.closed_empty
      | cons a t ih =>
        by_cases ha : a = y₁
        · have e : (fun x : Y.Carrier => x ∈ a :: t ∧ x ≠ y₁) =
              fun x => x ∈ t ∧ x ≠ y₁ := by
            funext x
            apply propext
            constructor
            · rintro ⟨hx, hx'⟩
              rcases List.mem_cons.mp hx with h | h
              · exact absurd (h.trans ha) hx'
              · exact ⟨h, hx'⟩
            · rintro ⟨hx, hx'⟩
              exact ⟨List.mem_cons_of_mem _ hx, hx'⟩
          exact (congrArg Y.IsClosed e).mpr ih
        · have e : (fun x : Y.Carrier => x ∈ a :: t ∧ x ≠ y₁) =
              fun x => x = a ∨ (x ∈ t ∧ x ≠ y₁) := by
            funext x
            apply propext
            constructor
            · rintro ⟨hx, hx'⟩
              rcases List.mem_cons.mp hx with h | h
              · exact Or.inl h
              · exact Or.inr ⟨h, hx'⟩
            · rintro (h | ⟨hx, hx'⟩)
              · exact ⟨List.mem_cons.mpr (Or.inl h), fun h' => ha (h.symm.trans h')⟩
              · exact ⟨List.mem_cons_of_mem _ hx, hx'⟩
          exact (congrArg Y.IsClosed e).mpr (Y.closed_union _ _ (hT a) ih)
    refine hconn (fun x => x = y₁) (fun x => x ∈ l ∧ x ≠ y₁) (hT y₁) (hcl l)
      ?_ (fun x _ h => h.2.2 h.1) ⟨y₁, h₁, rfl⟩ ⟨y₂, h₂, h₂, fun h => hne h.symm⟩
    intro x hx
    by_cases h : x = y₁
    · exact Or.inl h
    · exact Or.inr ⟨hx, h⟩
  have p1 : Part1 := by
    unfold Part1
    refine ⟨lift, ?_, ?_⟩
    · refine ⟨{ Carrier := Option Bool
                IsClosed := fun A => A none → ∀ x, A x
                closed_empty := fun h => h.elim
                closed_univ := fun _ _ => trivial
                closed_union := fun A B hA hB h x =>
                  h.elim (fun h => Or.inl (hA h x)) (fun h => Or.inr (hB h x))
                closed_sInter := fun F hF h x A hA => hF A hA (h A hA) x },
              { Carrier := Unit
                IsClosed := fun _ => True
                closed_empty := trivial
                closed_univ := trivial
                closed_union := fun _ _ _ _ => trivial
                closed_sInter := fun _ _ => trivial },
              fun _ => (), fun x => x ≠ none, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro C _ h x
        exact h
      · intro C _
        exact trivial
      · intro y
        exact ⟨none, rfl⟩
      · intro y C₁ C₂ hC₁ hC₂ hcov hdisj hne₁ hne₂
        rcases hcov none rfl with h | h
        · obtain ⟨x, hx, hc⟩ := hne₂
          exact hdisj x hx ⟨hC₁ h x, hc⟩
        · obtain ⟨x, hx, hc⟩ := hne₁
          exact hdisj x hx ⟨hc, hC₂ h x⟩
      · intro C₁ C₂ _ _ _ hdisj hne₁ hne₂
        obtain ⟨y₁, hs₁, hc₁⟩ := hne₁
        obtain ⟨y₂, _, hc₂⟩ := hne₂
        exact hdisj y₁ hs₁ ⟨hc₁, hc₂⟩
      · intro hconn
        refine hconn (fun x => x = some true) (fun x => x = some false)
          (fun h => (Option.some_ne_none true (Eq.symm h)).elim)
          (fun h => (Option.some_ne_none false (Eq.symm h)).elim) ?_ ?_
          ⟨some true, Option.some_ne_none true, rfl⟩
          ⟨some false, Option.some_ne_none false, rfl⟩
        · intro x hx
          rcases x with _ | b
          · exact absurd rfl hx
          · cases b
            · exact Or.inr rfl
            · exact Or.inl rfl
        · intro x _ h
          have h' := h.1.symm.trans h.2
          simp at h'
    · intro α β γ f' g H
      refine ⟨rfl, fun hs y => ⟨?_, ?_⟩⟩
      · intro h
        obtain ⟨x, hx, rfl⟩ := h
        exact hx
      · intro hy
        obtain ⟨x, rfl⟩ := hs y
        show ∃ x', preimage (fun x => g (f' x)) H x' ∧ f' x' = f' x
        exact ⟨x, hy, rfl⟩
  have p2 : Part2 := by
    unfold Part2
    intro D hdim H hH
    have h2 : 2 ≤ D.dimX' := by
      rw [D.dim_eq]
      exact hdim
    exact lift D.X D.X' D.f' D.f'_closed D.f'_surj D.f'_conn_fibers (preimage D.g H)
      (D.ample_connected h2 _ (D.pullback_ample H hH))
  have p3 : Part3 := by
    unfold Part3
    refine ⟨pull, fin, ?_⟩
    intro X Y f hcont hsurj hT l y₁ y₂ h₁ h₂ hne
    exact pull X Y f hcont hsurj (listSet l) (fin Y hT l y₁ y₂ h₁ h₂ hne)
  have p4 : Part4 := by
    unfold Part4
    refine ⟨?_, ?_⟩
    · intro X Y f hcont S hS C₁ C₂ hC₁ hC₂ hcov hdisj hne₁ hne₂
      refine hS (fun x => C₁ (f x)) (fun x => C₂ (f x)) (hcont C₁ hC₁) (hcont C₂ hC₂)
        ?_ ?_ ?_ ?_
      · intro x hx
        refine hcov (f x) ?_
        show ∃ x', S x' ∧ f x' = f x
        exact ⟨x, hx, rfl⟩
      · intro x hx
        refine hdisj (f x) ?_
        show ∃ x', S x' ∧ f x' = f x
        exact ⟨x, hx, rfl⟩
      · obtain ⟨y, hy, hc⟩ := hne₁
        obtain ⟨x, hx, rfl⟩ := hy
        exact ⟨x, hx, hc⟩
      · obtain ⟨y, hy, hc⟩ := hne₂
        obtain ⟨x, hx, rfl⟩ := hy
        exact ⟨x, hx, hc⟩
    · intro X Y Z f g hfc hfcl hfs hff hgc hgcl hgs hgf
      refine ⟨?_, ?_, ?_, ?_⟩
      · intro C hC
        exact hfc _ (hgc C hC)
      · intro C hC
        have e : (fun z : Z.Carrier => ∃ x, C x ∧ g (f x) = z) =
            fun z => ∃ y, (∃ x, C x ∧ f x = y) ∧ g y = z := by
          funext z
          apply propext
          constructor
          · rintro ⟨x, hx, rfl⟩
            exact ⟨f x, ⟨x, hx, rfl⟩, rfl⟩
          · rintro ⟨y, ⟨x, hx, rfl⟩, rfl⟩
            exact ⟨x, hx, rfl⟩
        exact (congrArg Z.IsClosed e).mpr (hgcl _ (hfcl C hC))
      · intro z
        obtain ⟨y, rfl⟩ := hgs z
        obtain ⟨x, rfl⟩ := hfs y
        exact ⟨x, rfl⟩
      · intro z
        exact lift X Y f hfcl hfs hff (fun y => g y = z) (hgf z)
  exact ⟨p1, p2, p3, p4⟩
