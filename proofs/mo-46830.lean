import OMAStatements.S_mo_46830
import Mathlib

/-!
Choose a complement E j of ker (d j), and a complement M j of the boundaries range (d j)
containing E (j+1). Let pE, pB be the projections onto E and the boundaries. The codifferential
is a left inverse of d on E composed with pB. The new metric on C (j+1) is the sum of the given
metrics evaluated on the E component, on the harmonic remainder and on the codifferential.
The Laplacian is then pB + pE, which gives the Hodge statements.
-/

theorem OMA.solution : type_of% @OMA.S_mo_46830.main := by
  intro C _ _ d hdd m
  choose E hE using fun j => (LinearMap.ker (d j)).exists_isCompl
  let pE : ∀ j, C j →ₗ[ℝ] C j := fun j =>
    Submodule.projection (E j) (LinearMap.ker (d j)) (hE j).symm
  have pE_mem : ∀ j x, pE j x ∈ E j := fun j x => Submodule.projection_apply_mem (hE j).symm x
  have pE_of_E : ∀ j x, x ∈ E j → pE j x = x := fun j _ hx =>
    Submodule.projection_apply_of_mem_left (hE j).symm hx
  have pE_zero : ∀ j x, pE j x = 0 ↔ d j x = 0 := fun j _ =>
    (Submodule.projection_apply_eq_zero_iff (hE j).symm).trans LinearMap.mem_ker
  have d_pE : ∀ j x, d j (pE j x) = d j x := by
    intro j x
    have h := Submodule.sub_projection_mem (hE j).symm x
    rw [LinearMap.mem_ker, map_sub, sub_eq_zero] at h
    exact h.symm
  have hM : ∀ j, ∃ M : Submodule ℝ (C (j+1)),
      IsCompl (LinearMap.range (d j)) M ∧ E (j+1) ≤ M := by
    intro j
    obtain ⟨H, hH⟩ := (LinearMap.range (d j) ⊔ E (j+1)).exists_isCompl
    refine ⟨H ⊔ E (j+1), ⟨?_, ?_⟩, le_sup_right⟩
    · rw [Submodule.disjoint_def]
      intro x hxB hxM
      obtain ⟨h, hh, e, he, rfl⟩ := Submodule.mem_sup.1 hxM
      have h0 : h = 0 := by
        have hmem : h ∈ LinearMap.range (d j) ⊔ E (j+1) := by
          rw [← add_sub_cancel_right h e]
          exact Submodule.sub_mem _ (Submodule.mem_sup_left hxB) (Submodule.mem_sup_right he)
        exact (Submodule.disjoint_def.1 hH.disjoint) h hmem hh
      subst h0
      rw [zero_add] at hxB ⊢
      obtain ⟨y, hy⟩ := LinearMap.mem_range.1 hxB
      have hk : e ∈ LinearMap.ker (d (j+1)) := by
        rw [LinearMap.mem_ker, ← hy]
        exact hdd j y
      exact (Submodule.disjoint_def.1 (hE (j+1)).disjoint) e hk he
    · rw [codisjoint_iff, eq_top_iff, ← codisjoint_iff.1 hH.codisjoint]
      exact sup_le (sup_le le_sup_left (le_sup_of_le_right le_sup_right))
        (le_sup_of_le_right le_sup_left)
  choose M hM1 hM2 using hM
  let pB : ∀ j, C (j+1) →ₗ[ℝ] C (j+1) := fun j =>
    Submodule.projection (LinearMap.range (d j)) (M j) (hM1 j)
  have pB_mem : ∀ j y, pB j y ∈ LinearMap.range (d j) := fun j y =>
    Submodule.projection_apply_mem (hM1 j) y
  have pB_of_B : ∀ j y, y ∈ LinearMap.range (d j) → pB j y = y := fun j _ hy =>
    Submodule.projection_apply_of_mem_left (hM1 j) hy
  have pB_E : ∀ j y, y ∈ E (j+1) → pB j y = 0 := fun j _ hy =>
    Submodule.projection_apply_of_mem_right (hM1 j) (hM2 j hy)
  have pE_pB : ∀ j y, pE (j+1) (pB j y) = 0 := by
    intro j y
    obtain ⟨z, hz⟩ := LinearMap.mem_range.1 (pB_mem j y)
    rw [pE_zero, ← hz]
    exact hdd j z
  have hinj : ∀ j, LinearMap.ker (d j ∘ₗ (E j).subtype) = ⊥ := by
    intro j
    rw [LinearMap.ker_eq_bot']
    intro e he
    exact Subtype.ext ((Submodule.disjoint_def.1 (hE j).disjoint) e (LinearMap.mem_ker.2 he) e.2)
  choose G hG using fun j => LinearMap.exists_leftInverse_of_injective _ (hinj j)
  have hGe : ∀ j (e : E j), G j (d j e) = e := fun j e => LinearMap.congr_fun (hG j) e
  let δ : ∀ j, C (j+1) →ₗ[ℝ] C j := fun j => (E j).subtype ∘ₗ G j ∘ₗ pB j
  have hδ : ∀ j y, δ j y = ((G j (pB j y) : E j) : C j) := fun _ _ => rfl
  have hδE : ∀ j y, δ j y ∈ E j := fun j y => by
    rw [hδ]
    exact (G j (pB j y)).2
  have F1 : ∀ j x, δ j (d j x) = pE j x := by
    intro j x
    rw [hδ, pB_of_B j _ (LinearMap.mem_range_self _ _), ← d_pE j x]
    exact congrArg Subtype.val (hGe j ⟨pE j x, pE_mem j x⟩)
  have F2 : ∀ j y, d j (δ j y) = pB j y := by
    intro j y
    obtain ⟨x, hx⟩ := LinearMap.mem_range.1 (pB_mem j y)
    have h3 : δ j y = δ j (d j x) := by
      rw [hδ, hδ, hx, pB_of_B j _ (pB_mem j y)]
    rw [h3, F1, d_pE, hx]
  have F3 : ∀ j z, δ j (δ (j+1) z) = 0 := by
    intro j z
    rw [hδ j]
    exact Submodule.coe_eq_zero.2 (by rw [pB_E j _ (hδE (j+1) z), map_zero])
  have P0l : ∀ j (y : C j), (m j).pair 0 y = 0 := by
    intro j y
    have h := (m j).scale 0 0 y
    rwa [zero_smul, zero_mul] at h
  have P0r : ∀ j (y : C j), (m j).pair y 0 = 0 := fun j y => by
    rw [(m j).sym]
    exact P0l j y
  let r : ∀ j, C (j+1) →ₗ[ℝ] C (j+1) := fun j => LinearMap.id - pE (j+1) - pB j
  have hr : ∀ j x, r j x = x - pE (j+1) x - pB j x := fun _ _ => rfl
  let Q : ∀ i, C (i+1) → C (i+1) → ℝ := fun i x y =>
    (m (i+1)).pair (pE (i+1) x) (pE (i+1) y) + (m (i+1)).pair (r i x) (r i y) +
      (m i).pair (δ i x) (δ i y)
  have hQ : ∀ i x y, Q i x y = (m (i+1)).pair (pE (i+1) x) (pE (i+1) y) +
      (m (i+1)).pair (r i x) (r i y) + (m i).pair (δ i x) (δ i y) := fun _ _ _ => rfl
  let g : ∀ i, OMA.S_mo_46830.MetricForm (C (i+1)) := fun i =>
    { pair := Q i
      sym := fun x y => by
        rw [hQ, hQ, (m (i+1)).sym (pE (i+1) x), (m (i+1)).sym (r i x), (m i).sym (δ i x)]
      add := fun x y z => by
        rw [hQ, hQ, hQ, map_add, map_add, map_add, (m (i+1)).add, (m (i+1)).add, (m i).add]
        ring
      scale := fun c x y => by
        rw [hQ, hQ, map_smul, map_smul, map_smul, (m (i+1)).scale, (m (i+1)).scale,
          (m i).scale]
        ring
      nn := fun x => by
        rw [hQ]
        have a1 := (m (i+1)).nn (pE (i+1) x)
        have a2 := (m (i+1)).nn (r i x)
        have a3 := (m i).nn (δ i x)
        linarith
      definite := fun x hx => by
        rw [hQ] at hx
        have a1 := (m (i+1)).nn (pE (i+1) x)
        have a2 := (m (i+1)).nn (r i x)
        have a3 := (m i).nn (δ i x)
        have e1 : pE (i+1) x = 0 := (m (i+1)).definite _ (by linarith)
        have e2 : r i x = 0 := (m (i+1)).definite _ (by linarith)
        have e3 : δ i x = 0 := (m i).definite _ (by linarith)
        have e4 : pB i x = 0 := by rw [← F2, e3, map_zero]
        rw [hr, e1, e4, sub_zero, sub_zero] at e2
        exact e2 }
  have adj : ∀ i (x : C (i+1)) (y : C (i+1+1)),
      (g (i+1)).pair (d (i+1) x) y = (g i).pair x (δ (i+1) y) := by
    intro i x y
    have hpEd : pE (i+1+1) (d (i+1) x) = 0 := (pE_zero _ _).2 (hdd (i+1) x)
    have hrd : r (i+1) (d (i+1) x) = 0 := by
      rw [hr, hpEd, pB_of_B (i+1) _ (LinearMap.mem_range_self _ _), sub_zero, sub_self]
    have hpEw : pE (i+1) (δ (i+1) y) = δ (i+1) y := pE_of_E _ _ (hδE (i+1) y)
    have hrw : r i (δ (i+1) y) = 0 := by
      rw [hr, hpEw, pB_E i _ (hδE (i+1) y), sub_self, sub_zero]
    show Q (i+1) (d (i+1) x) y = Q i x (δ (i+1) y)
    rw [hQ, hQ, hpEd, hrd, F1, hpEw, hrw, F3, P0l, P0l, P0r, P0r]
    ring
  refine ⟨δ, g, F3, adj, fun i => ?_⟩
  intro Δ
  have hΔ : ∀ x, Δ x = pB i x + pE (i+1) x := fun x => by
    show d i (δ i x) + δ (i+1) (d (i+1) x) = _
    rw [F2, F1]
  have hΔ0 : ∀ x, Δ x = 0 → pB i x = 0 ∧ pE (i+1) x = 0 := by
    intro x hx
    rw [hΔ] at hx
    have h1 := congrArg (pE (i+1)) hx
    rw [map_add, pE_pB, pE_of_E _ _ (pE_mem _ x), zero_add, map_zero] at h1
    refine ⟨?_, h1⟩
    rw [h1, add_zero] at hx
    exact hx
  refine ⟨fun x => ⟨fun hx => ?_, fun h12 => ?_⟩, fun x hx => ?_⟩
  · obtain ⟨h1, h2⟩ := hΔ0 x hx
    refine ⟨(pE_zero _ _).1 h2, ?_⟩
    rw [hδ]
    exact Submodule.coe_eq_zero.2 (by rw [h1, map_zero])
  · show d i (δ i x) + δ (i+1) (d (i+1) x) = 0
    rw [h12.2, h12.1, map_zero, map_zero, add_zero]
  · have hpEx : pE (i+1) x = 0 := (pE_zero _ _).2 hx
    have hBB : pB i (pB i x) = pB i x := pB_of_B i _ (pB_mem i x)
    refine ⟨x - pB i x, ⟨?_, δ i x, ?_⟩, ?_⟩
    · rw [hΔ, map_sub, map_sub, hBB, sub_self, hpEx, pE_pB, sub_zero, add_zero]
    · rw [sub_sub_cancel, F2]
    · rintro h' ⟨hh', y, hy⟩
      obtain ⟨hb, -⟩ := hΔ0 h' hh'
      have h4 : pB i (x - h') = x - h' :=
        pB_of_B i _ (by rw [hy]; exact LinearMap.mem_range_self _ _)
      rw [map_sub, hb, sub_zero] at h4
      rw [h4, sub_sub_cancel]
