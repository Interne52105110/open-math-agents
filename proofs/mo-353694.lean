import OMAStatements.S_mo_353694
import Mathlib

/-!
Only idempotence and orthogonality are used. Zero relations are always trivial: multiplying a
relation sum of elements a_i e_i on the right by e_j isolates a_j e_j (and symmetrically on the left).
If a = a E = E a with E a finite sum of the e_i, then a = sum of a e_i = sum of e_i a gives spanning.
Conversely, from decompositions a = sum over s of b_i e_i and a = sum over s' of e_i c_i, the sum E of
the e_i over s ∪ s' satisfies e_i E = e_i = E e_i for i in s ∪ s', hence a E = a = E a.
-/

theorem OMA.solution : type_of% @OMA.S_mo_353694.main := by
  intro A ι _ e he horth
  classical
  have hidem : ∀ i, e i * e i = e i := fun i => (he i).1
  have hL : ∀ (S : Finset ι) i, i ∈ S → e i * ∑ j ∈ S, e j = e i := by
    intro S i hi
    rw [Finset.mul_sum, Finset.sum_eq_single i (fun j _ hji => horth i j (Ne.symm hji))
      (fun h => absurd hi h), hidem]
  have hR : ∀ (S : Finset ι) i, i ∈ S → (∑ j ∈ S, e j) * e i = e i := by
    intro S i hi
    rw [Finset.sum_mul, Finset.sum_eq_single i (fun j _ hji => horth j i hji)
      (fun h => absurd hi h), hidem]
  constructor
  · rintro ⟨⟨hspL, -⟩, ⟨hspR, -⟩⟩ a
    obtain ⟨s, f, hf, hsum⟩ := hspL a
    obtain ⟨s', f', hf', hsum'⟩ := hspR a
    refine ⟨s ∪ s', ?_, ?_⟩
    · calc (∑ i ∈ s ∪ s', e i) * a = (∑ i ∈ s ∪ s', e i) * ∑ i ∈ s', f' i := by rw [hsum']
        _ = ∑ i ∈ s', f' i := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl (fun i hi => ?_)
          obtain ⟨b, hb⟩ := hf' i hi
          rw [hb, ← mul_assoc, hR _ i (Finset.mem_union_right _ hi)]
        _ = a := hsum'
    · calc a * (∑ i ∈ s ∪ s', e i) = (∑ i ∈ s, f i) * ∑ i ∈ s ∪ s', e i := by rw [hsum]
        _ = ∑ i ∈ s, f i := by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl (fun i hi => ?_)
          obtain ⟨b, hb⟩ := hf i hi
          rw [hb, mul_assoc, hL _ i (Finset.mem_union_left _ hi)]
        _ = a := hsum
  · intro h
    have indepL : ∀ (s : Finset ι) (f : ι → A), (∀ i ∈ s, ∃ a : A, f i = a * e i) →
        ∑ i ∈ s, f i = 0 → ∀ i ∈ s, f i = 0 := by
      intro s f hf hs j hj
      have key : (∑ i ∈ s, f i) * e j = f j := by
        rw [Finset.sum_mul, Finset.sum_eq_single j]
        · obtain ⟨b, hb⟩ := hf j hj
          rw [hb, mul_assoc, hidem]
        · intro i hi hij
          obtain ⟨b, hb⟩ := hf i hi
          rw [hb, mul_assoc, horth i j hij, mul_zero]
        · intro hn
          exact absurd hj hn
      rw [← key, hs, zero_mul]
    have indepR : ∀ (s : Finset ι) (f : ι → A), (∀ i ∈ s, ∃ a : A, f i = e i * a) →
        ∑ i ∈ s, f i = 0 → ∀ i ∈ s, f i = 0 := by
      intro s f hf hs j hj
      have key : e j * (∑ i ∈ s, f i) = f j := by
        rw [Finset.mul_sum, Finset.sum_eq_single j]
        · obtain ⟨b, hb⟩ := hf j hj
          rw [hb, ← mul_assoc, hidem]
        · intro i hi hij
          obtain ⟨b, hb⟩ := hf i hi
          rw [hb, ← mul_assoc, horth j i (Ne.symm hij), zero_mul]
        · intro hn
          exact absurd hj hn
      rw [← key, hs, mul_zero]
    refine ⟨⟨fun a => ?_, indepL⟩, ⟨fun a => ?_, indepR⟩⟩
    · obtain ⟨s, -, hs⟩ := h a
      refine ⟨s, fun i => a * e i, fun i _ => ⟨a, rfl⟩, ?_⟩
      show ∑ i ∈ s, a * e i = a
      rw [← Finset.mul_sum]
      exact hs
    · obtain ⟨s, hs, -⟩ := h a
      refine ⟨s, fun i => e i * a, fun i _ => ⟨a, rfl⟩, ?_⟩
      show ∑ i ∈ s, e i * a = a
      rw [← Finset.sum_mul]
      exact hs
