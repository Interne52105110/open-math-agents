import OMAStatements.S_oeis_a265731
import Mathlib

/-!
Every qualifying m is at least 2 and its bases and exponents can be taken at most m (base 1 gets
exponent 2, other bases have exponent below 2^x), so the bounded search is exact. The numbers
25 k^2 = (3k)^2 + (4k)^2 = (5k)^2 for k = 1..n give n distinct terms up to 25 n^2.
-/

theorem OMA.solution : type_of% @OMA.S_oeis_a265731.main := by
  have H1 : ∀ a x m : ℕ, 0 < a → 1 < x → a ^ x ≤ m → 2 ≤ m →
      a ≤ m ∧ ∃ x', 2 ≤ x' ∧ x' ≤ m ∧ a ^ x' = a ^ x := by
    intro a x m ha hx hm h2m
    have h1 : a ≤ a ^ x := Nat.le_self_pow (by omega) a
    refine ⟨le_trans h1 hm, ?_⟩
    by_cases h : a = 1
    · subst h
      exact ⟨2, le_refl 2, h2m, by simp⟩
    · refine ⟨x, hx, ?_, rfl⟩
      have h2 : x < 2 ^ x := x.lt_two_pow_self
      have h3 : 2 ^ x ≤ a ^ x := Nat.pow_le_pow_left (by omega) x
      omega
  have H2 : ∀ m, OMA.S_oeis_a265731.Qualifies m → OMA.S_oeis_a265731.Bounded m ∧ 2 ≤ m := by
    intro m hQ
    unfold OMA.S_oeis_a265731.Qualifies at hQ
    obtain ⟨a, b, c, x, y, z, ha, hb, hc, hx, hy, hz, hcz, hm⟩ := hQ
    have pa : 0 < a ^ x := pow_pos ha x
    have pb : 0 < b ^ y := pow_pos hb y
    have h2 : 2 ≤ m := by omega
    obtain ⟨ha', x', hx1, hx2, hx3⟩ := H1 a x m ha hx (by omega) h2
    obtain ⟨hb', y', hy1, hy2, hy3⟩ := H1 b y m hb hy (by omega) h2
    obtain ⟨hc', z', hz1, hz2, hz3⟩ := H1 c z m hc hz (le_of_eq hcz) h2
    refine ⟨?_, h2⟩
    unfold OMA.S_oeis_a265731.Bounded
    refine ⟨a, Finset.mem_Icc.mpr ⟨ha, ha'⟩, b, Finset.mem_Icc.mpr ⟨hb, hb'⟩,
      c, Finset.mem_Icc.mpr ⟨hc, hc'⟩, x', Finset.mem_Icc.mpr ⟨hx1, hx2⟩,
      y', Finset.mem_Icc.mpr ⟨hy1, hy2⟩, z', Finset.mem_Icc.mpr ⟨hz1, hz2⟩, ?_, ?_⟩
    · rw [hz3]
      exact hcz
    · rw [hx3, hy3]
      exact hm
  have H3 : ∀ m, OMA.S_oeis_a265731.Bounded m → OMA.S_oeis_a265731.Qualifies m := by
    intro m hB
    unfold OMA.S_oeis_a265731.Bounded at hB
    obtain ⟨a, ha, b, hb, c, hc, x, hx, y, hy, z, hz, h1, h2⟩ := hB
    rw [Finset.mem_Icc] at ha hb hc hx hy hz
    unfold OMA.S_oeis_a265731.Qualifies
    exact ⟨a, b, c, x, y, z, by omega, by omega, by omega, by omega, by omega, by omega, h1, h2⟩
  refine ⟨fun N => ?_, fun n hn => ?_⟩
  · unfold OMA.S_oeis_a265731.termsThrough
    refine ⟨Finset.pairwise_sort _ _, Finset.sort_nodup _ _, ?_⟩
    intro m
    rw [Finset.mem_sort, Finset.mem_filter, Finset.mem_Icc]
    constructor
    · rintro ⟨⟨_, h2⟩, hB⟩
      exact ⟨H3 m hB, h2⟩
    · rintro ⟨hQ, hN⟩
      obtain ⟨hB, h2⟩ := H2 m hQ
      exact ⟨⟨by omega, hN⟩, hB⟩
  · unfold OMA.S_oeis_a265731.termsThrough
    rw [Finset.length_sort]
    have hsub : (Finset.Icc 1 n).image (fun k => 25 * k ^ 2) ⊆
        (Finset.Icc 1 (25 * n ^ 2)).filter OMA.S_oeis_a265731.Bounded := by
      intro v hv
      rw [Finset.mem_image] at hv
      obtain ⟨k, hk, rfl⟩ := hv
      rw [Finset.mem_Icc] at hk
      rw [Finset.mem_filter, Finset.mem_Icc]
      have hkk : k ^ 2 ≤ n ^ 2 := Nat.pow_le_pow_left hk.2 2
      have hk1 : 0 < k ^ 2 := pow_pos (by omega) 2
      refine ⟨⟨by omega, by omega⟩, (H2 _ ?_).1⟩
      unfold OMA.S_oeis_a265731.Qualifies
      exact ⟨3 * k, 4 * k, 5 * k, 2, 2, 2, by omega, by omega, by omega, by norm_num,
        by norm_num, by norm_num, by ring, by ring⟩
    have hinj : Function.Injective (fun k : ℕ => 25 * k ^ 2) := by
      intro k l hkl
      have h1 : 25 * k ^ 2 = 25 * l ^ 2 := hkl
      have h2 : k ^ 2 = l ^ 2 := by omega
      exact Nat.pow_left_injective (by norm_num) h2
    have hc := Finset.card_le_card hsub
    rw [Finset.card_image_of_injective _ hinj, Nat.card_Icc] at hc
    omega
