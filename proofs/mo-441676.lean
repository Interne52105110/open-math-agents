import OMAStatements.S_mo_441676
import Mathlib

/-!
Pure logic. On an irreducible space a closed set containing a nonempty open set is everything
(otherwise its open complement would meet the open set); this gives parts 1 and 3. Part 2 is a
finite check on the explicit model, and part 4 is an induction on the span predicate.
-/

theorem OMA.solution : type_of% @OMA.S_mo_441676.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro D T hirr hopen hne hclosed
    have hall : ∀ w, OMA.S_mo_441676.ProjectedS D w := by
      intro w
      by_contra hw
      obtain ⟨z, hz1, hz2⟩ := hirr _ _ hopen hclosed hne ⟨w, hw⟩
      exact hz2 ⟨D.phi z.val.2, D.phi_in_gamma _ hz1, D.phi_contains _ _ hz1 z.property⟩
    refine ⟨hall, ?_⟩
    intro H L hL huniq p hp
    obtain ⟨L', hL', hpL'⟩ := hall ⟨(p, H), hp⟩
    have hEq : L' = L := huniq L' hL'
    have hpL : D.InL p L' := hpL'
    rw [hEq] at hpL
    exact hpL
  · intro D TY hirr hopen hne hclosed H L hL p hp
    by_contra hcon
    obtain ⟨z, ⟨hzU, hzeq⟩, hz2⟩ :=
      hirr _ _ hopen hclosed hne ⟨⟨(p, H, L), hp, hL⟩, hcon⟩
    have h3 : D.InL z.val.1 (D.phi z.val.2.1) := D.phi_contains _ _ hzU z.property.1
    have h5 : D.InL z.val.1 z.val.2.2 := by
      rw [hzeq]
      exact h3
    exact hz2 h5
  · have aux : ∀ (p : Fin 3) (H : Option (Fin 3))
        (hw : OMA.S_mo_441676.lineP2Data.InH p H),
        OMA.S_mo_441676.ProjectedS OMA.S_mo_441676.lineP2Data ⟨(p, H), hw⟩ := by
      intro p H hw
      cases H with
      | none => exact ⟨p, trivial, rfl⟩
      | some x => exact ⟨x, rfl, hw⟩
    refine ⟨fun w => aux w.val.1 w.val.2 w.property, 0, trivial, 1, trivial, ?_⟩
    show ¬ ((1 : Fin 3) = 0)
    decide
  · intro H_sp T h hirr husc
    have hA : ∀ U : H_sp → Prop, T.IsOpen U → (∃ H, U H) →
        (∀ H, U H → 1 ≤ h H) → ∀ H, 1 ≤ h H := by
      intro U hU hne hall H
      by_contra hH
      obtain ⟨z, hz1, hz2⟩ := hirr _ _ hU (husc 1) hne ⟨H, hH⟩
      exact hz2 (hall z hz1)
    refine ⟨hA, ?_⟩
    intro H₀ h0
    refine ⟨?_, ⟨H₀, h0⟩, ?_⟩
    · have he : (fun H => h H = 0) = (fun x => ¬ 1 ≤ h x) := by
        funext x
        exact propext ⟨fun h1 => by omega, fun h1 => by omega⟩
      have hop : T.IsOpen (fun x => ¬ 1 ≤ h x) := husc 1
      rw [he]
      exact hop
    · intro U hU hne hall
      have h1 := hA U hU hne hall H₀
      omega
  · intro K V R VS X₀ beta hspan hX v
    have hv := hspan v
    clear hspan
    induction hv with
    | zero => exact beta.map_zero
    | cons a x y hx _ ih =>
      rw [beta.map_add, beta.map_smul, hX x hx, ih, R.mul_zero, R.zero_add]
