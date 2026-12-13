import OMAStatements.S_mo_352462
import Mathlib

/-!
Project the closed transporter conditions along the compact group.
The strict stratum is a finite union over the larger orbit types.
Subconjugacy is unchanged along each normalizer orbit.
-/

open OMA.S_mo_352462 in
theorem OMA.solution : type_of% @OMA.S_mo_352462.main := by
  classical
  intro G X _ _ _ _ _ _ _ _ _ K hK
  have hn : IsClosed (Subgroup.normalizer (K : Set G) : Set G) := by
    have e : (Subgroup.normalizer (K : Set G) : Set G) =
        ⋂ k ∈ K, {g : G | g * k * g⁻¹ ∈ K ∧ g⁻¹ * k * g ∈ K} := by
      ext g
      simp only [Set.mem_iInter, Set.mem_ofPred_eq]
      constructor
      · intro h k hk
        exact ⟨(h k).mp hk, (h _).mpr (by simpa [mul_assoc] using hk)⟩
      · intro h k
        exact ⟨fun hk => (h k hk).1, fun hk => by
          simpa [mul_assoc] using (h _ hk).2⟩
    rw [e]
    exact isClosed_iInter fun k => isClosed_iInter fun _ =>
      (hK.preimage (show Continuous (fun g : G => g * k * g⁻¹) by fun_prop)).inter
        (hK.preimage (show Continuous (fun g : G => g⁻¹ * k * g) by fun_prop))
  refine ⟨fun x => isClosed_eq (continuous_id.smul (continuous_const (y := x)))
    continuous_const, hn, ?_⟩
  intro S hs anti H π XH YH
  let F := fixedSet (X := X) K
  have hc : IsClosed F := by
    have e : F = ⋂ k ∈ K, {x : X | k • x = x} := by
      ext x
      simp [F, fixedSet]
    rw [e]
    exact isClosed_iInter fun k => isClosed_iInter fun _ =>
      isClosed_eq (continuous_const.smul continuous_id) continuous_id
  have : CompactSpace ↥F := isCompact_iff_compactSpace.mp hc.isCompact
  let T := fun x : F => MulAction.stabilizer G (x : X)
  have trans : ∀ {A B C : Subgroup G}, SubConjSubgroup A B →
      SubConjSubgroup B C → SubConjSubgroup A C := by
    rintro A B C ⟨g, hg⟩ ⟨u, hu⟩
    exact ⟨u * g, fun k hk => by simpa [mul_assoc] using hu _ (hg k hk)⟩
  have pair : ∀ {A B : Subgroup G}, IsConjSubgroup A B →
      SubConjSubgroup A B ∧ SubConjSubgroup B A := by
    rintro A B ⟨g, hg⟩
    exact ⟨⟨g, fun k => (hg k).mp⟩, ⟨g⁻¹, fun k hk =>
      (hg _).mpr (by simpa [mul_assoc] using hk)⟩⟩
  have orbit : ∀ {x y : F}, π x = π y → SubConjSubgroup (T y) (T x) := by
    intro x y he
    obtain ⟨g, rfl⟩ := MulAction.mem_orbit_iff.mp
      (MulAction.orbitRel_apply.mp (Quotient.exact he))
    refine ⟨g.1, fun k hk => ?_⟩
    change k • (y : X) = _ at hk
    change (g.1 * k * g.1⁻¹) • (g.1 • (y : X)) = g.1 • (y : X)
    simp [mul_smul, hk]
  have closed : ∀ A : Subgroup G, IsClosed (π '' geStratum K A) := by
    intro A
    have hπ : Topology.IsQuotientMap π := isQuotientMap_quotient_mk'
    rw [← hπ.isClosed_preimage]
    have e : π ⁻¹' (π '' geStratum K A) =
        Prod.snd '' (⋂ k ∈ A, {p : G × ↥F | (p.1 * k * p.1⁻¹) • (p.2 : X) = p.2}) := by
      ext x
      constructor
      · rintro ⟨y, hy, he⟩
        obtain ⟨g, hg⟩ := trans hy (orbit he.symm)
        exact ⟨(g,x), Set.mem_iInter.mpr fun k => Set.mem_iInter.mpr fun hk => hg k hk, rfl⟩
      · rintro ⟨⟨g,y⟩, hy, rfl⟩
        exact ⟨y, ⟨g, fun k hk => Set.mem_iInter.mp (Set.mem_iInter.mp hy k) hk⟩, rfl⟩
    rw [e]
    apply isClosedMap_snd_of_compactSpace
    exact isClosed_iInter fun k => isClosed_iInter fun _ =>
      isClosed_eq (show Continuous (fun p : G × ↥F =>
        (p.1 * k * p.1⁻¹) • (p.2 : X)) by fun_prop)
        (show Continuous (fun p : G × ↥F => (p.2 : X)) by fun_prop)
  have cy : IsClosed YH := by
    let U := S.filter fun A => SubConjSubgroup H A ∧ ¬ SubConjSubgroup A H
    have e : YH = ⋃ A ∈ U, π '' geStratum K A := by
      ext z
      simp only [Set.mem_iUnion, U, Finset.mem_filter]
      constructor
      · rintro ⟨x, ⟨hx, hne⟩, rfl⟩
        obtain ⟨A, ha, he⟩ := hs x
        obtain ⟨p,q⟩ := pair he
        exact ⟨A, ⟨ha, trans hx q, fun r => hne (anti _ _ hx (trans q r))⟩, x, p, rfl⟩
      · rintro ⟨A, ⟨_, p, q⟩, x, hx, rfl⟩
        exact ⟨x, ⟨trans p hx, fun he => q (trans hx (pair he).2)⟩, rfl⟩
    rw [e]
    exact isClosed_biUnion_finset fun A _ => closed A
  refine ⟨closed H, (closed H).isCompact, cy, cy.isCompact,
    Set.image_mono Set.sdiff_subset, Set.Subset.antisymm ?_ ?_⟩
  · rintro _ ⟨⟨x, hx, rfl⟩, hy⟩
    exact ⟨x, Classical.byContradiction fun h => hy ⟨x, ⟨hx,h⟩, rfl⟩, rfl⟩
  · rintro _ ⟨x, hx, rfl⟩
    refine ⟨⟨x, (pair hx).1, rfl⟩, ?_⟩
    rintro ⟨y, ⟨hy, hn'⟩, he⟩
    exact hn' (anti _ _ hy (trans (orbit he.symm) (pair hx).2))
