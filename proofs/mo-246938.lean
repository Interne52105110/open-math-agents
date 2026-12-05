import OMAStatements.S_mo_246938
import Mathlib

/-!
Counterexample: p = (0,0), q = (1,0), r = (1,1). The two-edge path has exactly the two
straight facets [p,q] and [q,r], while every straight facet of the segment [p,r] is [p,r]
itself, so the claimed inequality would read 4 ≤ 3.
-/

open OMA.S_mo_246938 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_246938.main) := by
  intro h
  have hseg : ∀ a1 a2 b1 b2 z1 z2 : ℝ, (z1, z2) ∈ segment ℝ (a1, a2) (b1, b2) →
      ∃ v : ℝ, 0 ≤ v ∧ v ≤ 1 ∧ z1 = a1 + v * (b1 - a1) ∧ z2 = a2 + v * (b2 - a2) := by
    rintro a1 a2 b1 b2 z1 z2 ⟨u, v, hu, hv, huv, h⟩
    simp only [Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul, Prod.mk.injEq] at h
    exact ⟨v, hv, by linarith, by linear_combination -h.1 + a1 * huv,
      by linear_combination -h.2 + a2 * huv⟩
  have hmem : ∀ a1 a2 b1 b2 u v z1 z2 : ℝ, 0 ≤ u → 0 ≤ v → u + v = 1 →
      z1 = u * a1 + v * b1 → z2 = u * a2 + v * b2 → (z1, z2) ∈ segment ℝ (a1, a2) (b1, b2) := by
    intro a1 a2 b1 b2 u v z1 z2 hu hv huv h1 h2
    subst h1 h2
    exact ⟨u, v, hu, hv, huv, by simp⟩
  have hP : ∀ x y : ℝ, (x, y) ∈ segment ℝ ((0:ℝ), (0:ℝ)) ((1:ℝ), (0:ℝ)) ↔
      (0 ≤ x ∧ x ≤ 1 ∧ y = 0) := by
    intro x y
    constructor
    · intro hz
      obtain ⟨_, _, _, _, _⟩ := hseg 0 0 1 0 x y hz
      exact ⟨by linarith, by linarith, by linarith⟩
    · rintro ⟨h1, h2, h3⟩
      exact hmem 0 0 1 0 (1 - x) x x y (by linarith) h1 (by ring) (by ring)
        (by linear_combination h3)
  have hQ : ∀ x y : ℝ, (x, y) ∈ segment ℝ ((1:ℝ), (0:ℝ)) ((1:ℝ), (1:ℝ)) ↔
      (x = 1 ∧ 0 ≤ y ∧ y ≤ 1) := by
    intro x y
    constructor
    · intro hz
      obtain ⟨_, _, _, _, _⟩ := hseg 1 0 1 1 x y hz
      exact ⟨by linarith, by linarith, by linarith⟩
    · rintro ⟨h1, h2, h3⟩
      exact hmem 1 0 1 1 (1 - y) y x y (by linarith) h2 (by ring) (by linear_combination h1)
        (by ring)
  have hpq : ((0:ℝ), (0:ℝ)) ≠ ((1:ℝ), (0:ℝ)) := by simp
  have hqr : ((1:ℝ), (0:ℝ)) ≠ ((1:ℝ), (1:ℝ)) := by simp
  have hpr : ((0:ℝ), (0:ℝ)) ≠ ((1:ℝ), (1:ℝ)) := by simp
  have hinter : segment ℝ ((0:ℝ), (0:ℝ)) ((1:ℝ), (0:ℝ)) ∩ segment ℝ ((1:ℝ), (0:ℝ)) ((1:ℝ), (1:ℝ))
      = {((1:ℝ), (0:ℝ))} := by
    ext ⟨x, y⟩
    rw [Set.mem_inter_iff, hP, hQ, Set.mem_singleton_iff]
    constructor
    · rintro ⟨⟨-, -, h3⟩, h4, -, -⟩
      rw [h3, h4]
    · intro hz
      rw [Prod.mk.injEq] at hz
      rw [hz.1, hz.2]
      norm_num
  have hR : ∀ x y : Plane, x ≠ y → (straightFacets (convexHull ℝ ({x, y} : Set Plane))).ncard ≤ 1 := by
    intro x y hxy
    rw [convexHull_pair]
    have hsub : straightFacets (segment ℝ x y) ⊆ {segment ℝ x y} := by
      rintro e ⟨-, he, hmax⟩
      exact Set.Subset.antisymm he (hmax _ _ hxy he subset_rfl)
    have := Set.ncard_le_ncard hsub (Set.finite_singleton _)
    rwa [Set.ncard_singleton] at this
  have hPf : segment ℝ ((0:ℝ), (0:ℝ)) ((1:ℝ), (0:ℝ)) ∈ straightFacets
      (segment ℝ ((0:ℝ), (0:ℝ)) ((1:ℝ), (0:ℝ)) ∪ segment ℝ ((1:ℝ), (0:ℝ)) ((1:ℝ), (1:ℝ))) := by
    refine ⟨⟨_, _, hpq, rfl⟩, Set.subset_union_left, ?_⟩
    rintro ⟨a1, a2⟩ ⟨b1, b2⟩ - hPa has ⟨z1, z2⟩ hz
    obtain ⟨v0, -, -, e01, e02⟩ := hseg a1 a2 b1 b2 0 0 (hPa (left_mem_segment ℝ _ _))
    obtain ⟨v1, -, -, e11, e12⟩ := hseg a1 a2 b1 b2 1 0 (hPa (right_mem_segment ℝ _ _))
    obtain ⟨v, -, -, -, h2⟩ := hseg a1 a2 b1 b2 z1 z2 hz
    have hne : (v1 - v0) * (b1 - a1) = 1 := by linear_combination e01 - e11
    have hb2 : (v1 - v0) * (b2 - a2) = 0 := by linear_combination e02 - e12
    rcases mul_eq_zero.mp hb2 with h0 | h0
    · rw [h0] at hne
      simp at hne
    have ha2 : a2 = 0 := by linear_combination -e02 - v0 * h0
    have hz2 : z2 = 0 := by linear_combination h2 + ha2 + v * h0
    have hz' := has hz
    rw [Set.mem_union, hP, hQ] at hz'
    rw [hP]
    rcases hz' with ⟨p1, p2, -⟩ | ⟨_, -, -⟩
    · exact ⟨p1, p2, hz2⟩
    · exact ⟨by linarith, by linarith, hz2⟩
  have hQf : segment ℝ ((1:ℝ), (0:ℝ)) ((1:ℝ), (1:ℝ)) ∈ straightFacets
      (segment ℝ ((0:ℝ), (0:ℝ)) ((1:ℝ), (0:ℝ)) ∪ segment ℝ ((1:ℝ), (0:ℝ)) ((1:ℝ), (1:ℝ))) := by
    refine ⟨⟨_, _, hqr, rfl⟩, Set.subset_union_right, ?_⟩
    rintro ⟨a1, a2⟩ ⟨b1, b2⟩ - hQa has ⟨z1, z2⟩ hz
    obtain ⟨v0, -, -, e01, e02⟩ := hseg a1 a2 b1 b2 1 0 (hQa (left_mem_segment ℝ _ _))
    obtain ⟨v1, -, -, e11, e12⟩ := hseg a1 a2 b1 b2 1 1 (hQa (right_mem_segment ℝ _ _))
    obtain ⟨v, -, -, h1, -⟩ := hseg a1 a2 b1 b2 z1 z2 hz
    have hne : (v1 - v0) * (b2 - a2) = 1 := by linear_combination e02 - e12
    have hb1 : (v1 - v0) * (b1 - a1) = 0 := by linear_combination e01 - e11
    rcases mul_eq_zero.mp hb1 with h0 | h0
    · rw [h0] at hne
      simp at hne
    have ha1 : a1 = 1 := by linear_combination -e01 - v0 * h0
    have hz1 : z1 = 1 := by linear_combination h1 + ha1 + v * h0
    have hz' := has hz
    rw [Set.mem_union, hP, hQ] at hz'
    rw [hQ]
    rcases hz' with ⟨_, _, _⟩ | ⟨-, q2, q3⟩
    · exact ⟨hz1, by linarith, by linarith⟩
    · exact ⟨hz1, q2, q3⟩
  have hL : straightFacets
      (segment ℝ ((0:ℝ), (0:ℝ)) ((1:ℝ), (0:ℝ)) ∪ segment ℝ ((1:ℝ), (0:ℝ)) ((1:ℝ), (1:ℝ))) =
      {segment ℝ ((0:ℝ), (0:ℝ)) ((1:ℝ), (0:ℝ)), segment ℝ ((1:ℝ), (0:ℝ)) ((1:ℝ), (1:ℝ))} := by
    apply Set.Subset.antisymm
    · rintro e ⟨⟨⟨a1, a2⟩, ⟨b1, b2⟩, -, rfl⟩, hes, hmax⟩
      rw [Set.mem_insert_iff, Set.mem_singleton_iff]
      have ha := hes (left_mem_segment ℝ _ _)
      have hb := hes (right_mem_segment ℝ _ _)
      rw [Set.mem_union, hP, hQ] at ha hb
      by_cases h2 : a2 = 0 ∧ b2 = 0
      · left
        have hsub : segment ℝ (a1, a2) (b1, b2) ⊆ segment ℝ ((0:ℝ), (0:ℝ)) ((1:ℝ), (0:ℝ)) := by
          rintro ⟨z1, z2⟩ hz
          obtain ⟨v, -, -, -, hz2⟩ := hseg a1 a2 b1 b2 z1 z2 hz
          have hz0 : z2 = 0 := by linear_combination hz2 + (1 - v) * h2.1 + v * h2.2
          have hz' := hes hz
          rw [Set.mem_union, hP, hQ] at hz'
          rw [hP]
          rcases hz' with ⟨p1, p2, -⟩ | ⟨_, -, -⟩
          · exact ⟨p1, p2, hz0⟩
          · exact ⟨by linarith, by linarith, hz0⟩
        exact Set.Subset.antisymm hsub (hmax _ _ hpq hsub Set.subset_union_left)
      by_cases h1 : a1 = 1 ∧ b1 = 1
      · right
        have hsub : segment ℝ (a1, a2) (b1, b2) ⊆ segment ℝ ((1:ℝ), (0:ℝ)) ((1:ℝ), (1:ℝ)) := by
          rintro ⟨z1, z2⟩ hz
          obtain ⟨v, -, -, hz1, -⟩ := hseg a1 a2 b1 b2 z1 z2 hz
          have hz0 : z1 = 1 := by linear_combination hz1 + (1 - v) * h1.1 + v * h1.2
          have hz' := hes hz
          rw [Set.mem_union, hP, hQ] at hz'
          rw [hQ]
          rcases hz' with ⟨_, _, _⟩ | ⟨-, q2, q3⟩
          · exact ⟨hz0, by linarith, by linarith⟩
          · exact ⟨hz0, q2, q3⟩
        exact Set.Subset.antisymm hsub (hmax _ _ hqr hsub Set.subset_union_right)
      exfalso
      have hm := hes (hmem a1 a2 b1 b2 (1 / 2) (1 / 2) ((a1 + b1) / 2) ((a2 + b2) / 2)
        (by norm_num) (by norm_num) (by norm_num) (by ring) (by ring))
      rw [Set.mem_union, hP, hQ] at hm
      rcases ha with ⟨_, _, _⟩ | ⟨_, _, _⟩ <;> rcases hb with ⟨_, _, _⟩ | ⟨_, _, _⟩
      · exact h2 ⟨by linarith, by linarith⟩
      · rcases hm with ⟨_, _, _⟩ | ⟨_, _, _⟩
        · exact h2 ⟨by linarith, by linarith⟩
        · exact h1 ⟨by linarith, by linarith⟩
      · rcases hm with ⟨_, _, _⟩ | ⟨_, _, _⟩
        · exact h2 ⟨by linarith, by linarith⟩
        · exact h1 ⟨by linarith, by linarith⟩
      · exact h1 ⟨by linarith, by linarith⟩
    · intro e he
      rw [Set.mem_insert_iff, Set.mem_singleton_iff] at he
      rcases he with rfl | rfl
      · exact hPf
      · exact hQf
  have hPQ : segment ℝ ((0:ℝ), (0:ℝ)) ((1:ℝ), (0:ℝ)) ≠ segment ℝ ((1:ℝ), (0:ℝ)) ((1:ℝ), (1:ℝ)) := by
    intro hPQ
    have h0 : ((0:ℝ), (0:ℝ)) ∈ segment ℝ ((0:ℝ), (0:ℝ)) ((1:ℝ), (0:ℝ)) := left_mem_segment ℝ _ _
    rw [hPQ, hQ] at h0
    norm_num at h0
  have h' := h ((0:ℝ), (0:ℝ)) ((1:ℝ), (0:ℝ)) ((1:ℝ), (1:ℝ)) hpq hqr hpr hinter
  rw [hL, Set.ncard_pair hPQ] at h'
  have := hR _ _ hpr
  omega
