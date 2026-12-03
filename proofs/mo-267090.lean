import OMAStatements.S_mo_267090
import Mathlib

/-!
A finite p-group is nilpotent, so it satisfies the normalizer condition: the proper subgroup A
is strictly contained in its normalizer. For the second part, if a in A commutes with x outside A
but is not central, its class generates the quotient of A by the center (prime order), so every
element of A is a power of a times a central element and commutes with x; then x centralizes A,
hence lies in A, a contradiction.
-/

open Subgroup in
theorem OMA.solution : type_of% @OMA.S_mo_267090.main := by
  intro G _ _ p _ hG A hA hC hq
  refine ⟨?_, ?_⟩
  · have hN := hG.isNilpotent
    have hlt : A < normalizer A :=
      Group.normalizerCondition_of_isNilpotent A (lt_top_iff_ne_top.mpr hA)
    obtain ⟨x, hx1, hx2⟩ := SetLike.exists_of_lt hlt
    exact ⟨x, hx1, hx2⟩
  · intro x hx a ha
    constructor
    · intro hax
      by_contra hac
      apply hx
      have hfact : Fact (Nat.Prime (Nat.card (A ⧸ (center G).subgroupOf A))) := ⟨hq⟩
      have hne : (QuotientGroup.mk (⟨a, ha⟩ : A) : A ⧸ (center G).subgroupOf A) ≠ 1 := by
        rw [Ne, QuotientGroup.eq_one_iff, Subgroup.mem_subgroupOf]
        exact hac
      rw [← hC, Subgroup.mem_centralizer_iff]
      intro b hb
      have hmem := mem_zpowers_of_prime_card rfl hne
        (g' := (QuotientGroup.mk (⟨b, hb⟩ : A) : A ⧸ (center G).subgroupOf A))
      obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp hmem
      rw [← QuotientGroup.mk_zpow] at hk
      have hz0 := QuotientGroup.eq.mp hk
      rw [Subgroup.mem_subgroupOf] at hz0
      have hz : (a ^ k)⁻¹ * b ∈ center G := by simpa using hz0
      have hzc := Subgroup.mem_center_iff.mp hz x
      have hb' : b = a ^ k * ((a ^ k)⁻¹ * b) := by group
      have hcomm : Commute (a ^ k * ((a ^ k)⁻¹ * b)) x :=
        (hax.zpow_left k).mul_left hzc.symm
      rw [← hb'] at hcomm
      exact hcomm
    · intro hac
      exact (Subgroup.mem_center_iff.mp hac x).symm
