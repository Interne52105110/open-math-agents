import OMAStatements.S_mo_292406
import Mathlib

/-!
Bound each summand. If x is in S, a pair through x must contain x (else three points of S are
collinear), so the pairs inject into two copies of S minus x. If x is not in S, the first
coordinate is injective on the pairs through x: two pairs sharing a first point a would give
two other points of S on the line through a and x, hence three collinear points of S.
-/

theorem OMA.solution : type_of% @OMA.S_mo_292406.main := by
  intro S N h
  classical
  apply Finset.sum_le_sum
  intro x _
  have hmem : ∀ p, p ∈ OMA.S_mo_292406.pairsThrough S x ↔
      (p.1 ∈ S ∧ p.2 ∈ S) ∧ p.1 ≠ p.2 ∧ OMA.S_mo_292406.collinear p.1 p.2 x := by
    intro p
    unfold OMA.S_mo_292406.pairsThrough
    rw [Finset.mem_filter, Finset.mem_product]
  split_ifs with hx
  · have hsub : OMA.S_mo_292406.pairsThrough S x ⊆
        (S.erase x).image (fun b => (x, b)) ∪ (S.erase x).image (fun a => (a, x)) := by
      intro p hp
      rw [hmem] at hp
      obtain ⟨⟨h1, h2⟩, h12, hc⟩ := hp
      rw [Finset.mem_union, Finset.mem_image, Finset.mem_image]
      by_cases ha : p.1 = x
      · left
        refine ⟨p.2, Finset.mem_erase.mpr ⟨fun e => h12 (ha.trans e.symm), h2⟩, ?_⟩
        rw [← ha]
      · by_cases hb : p.2 = x
        · right
          refine ⟨p.1, Finset.mem_erase.mpr ⟨ha, h1⟩, ?_⟩
          rw [← hb]
        · exact absurd hc (h _ h1 _ h2 x hx h12 ha hb)
    calc (OMA.S_mo_292406.pairsThrough S x).card
        ≤ ((S.erase x).image (fun b => (x, b)) ∪ (S.erase x).image (fun a => (a, x))).card :=
          Finset.card_le_card hsub
      _ ≤ ((S.erase x).image (fun b => (x, b))).card
            + ((S.erase x).image (fun a => (a, x))).card :=
          Finset.card_union_le _ _
      _ ≤ (S.erase x).card + (S.erase x).card :=
          Nat.add_le_add Finset.card_image_le Finset.card_image_le
      _ = 2 * (S.card - 1) := by rw [Finset.card_erase_of_mem hx]; omega
  · apply Finset.card_le_card_of_injOn Prod.fst
    · intro p hp
      exact ((hmem p).1 hp).1.1
    · intro p hp q hq hpq
      obtain ⟨⟨hp1, hp2⟩, hp12, hpc⟩ := (hmem p).1 hp
      obtain ⟨⟨_, hq2⟩, hq12, hqc⟩ := (hmem q).1 hq
      have hpq' : p.1 = q.1 := hpq
      refine Prod.ext hpq' ?_
      by_contra hne
      have hq12' : p.1 ≠ q.2 := by rw [hpq']; exact hq12
      apply h p.1 hp1 p.2 hp2 q.2 hq2 hp12 hq12' hne
      have hxa : x ≠ p.1 := fun e => hx (e ▸ hp1)
      rw [← hpq'] at hqc
      unfold OMA.S_mo_292406.collinear at *
      by_cases hw1 : x.1 - p.1.1 = 0
      · have hw2 : x.2 - p.1.2 ≠ 0 :=
          fun e => hxa (Prod.ext (sub_eq_zero.1 hw1) (sub_eq_zero.1 e))
        apply mul_right_cancel₀ hw2
        linear_combination (q.2.2 - p.1.2) * hpc - (p.2.2 - p.1.2) * hqc
      · apply mul_right_cancel₀ hw1
        linear_combination (q.2.1 - p.1.1) * hpc - (p.2.1 - p.1.1) * hqc
