import OMAStatements.S_mo_458760
import Mathlib

/-!
An increasing continuous real function with prescribed endpoint
values maps onto the target interval by intermediate values.
Apply this to rescaling and to the convex combination.
-/

open OMA.S_mo_458760 in
theorem OMA.solution : type_of% @OMA.S_mo_458760.main := by
  have make (a b : ℝ) (ha : 0 < a) (F : Set.Icc (0 : ℝ) a → ℝ)
      (hc : Continuous F) (hm : Monotone F)
      (hz : F ⟨0, le_rfl, ha.le⟩ = 0) (he : F ⟨a, ha.le, le_rfl⟩ = b) :
      ∃ f : Set.Icc (0 : ℝ) a → Set.Icc (0 : ℝ) b,
        Reparam a b f ∧ ∀ x, (f x : ℝ) = F x := by
    have hr (x : Set.Icc (0 : ℝ) a) : F x ∈ Set.Icc (0 : ℝ) b :=
      ⟨hz ▸ hm (show (⟨0, le_rfl, ha.le⟩ : Set.Icc (0 : ℝ) a) ≤ x from x.property.1),
       he ▸ hm (show x ≤ (⟨a, ha.le, le_rfl⟩ : Set.Icc (0 : ℝ) a) from x.property.2)⟩
    refine ⟨fun x => ⟨F x, hr x⟩, ⟨hc.subtype_mk _, fun _ _ h => hm h, ?_⟩, fun _ => rfl⟩
    intro y
    let _ : PreconnectedSpace (Set.Icc (0 : ℝ) a) := Subtype.preconnectedSpace isPreconnected_Icc
    obtain ⟨x,hx⟩ := intermediate_value_univ ⟨0, le_rfl, ha.le⟩ ⟨a, ha.le, le_rfl⟩ hc
      (show y.val ∈ Set.Icc _ _ by rw [hz, he]; exact y.property)
    exact ⟨x, Subtype.ext hx⟩
  refine ⟨fun _ _ => ⟨continuous_id, monotone_id, Function.surjective_id⟩, ?_, ?_, ?_⟩
  · rintro a b c _ _ _ f g ⟨hf,mf,sf⟩ ⟨hg,mg,sg⟩
    exact ⟨hg.comp hf, mg.comp mf, sg.comp sf⟩
  · intro a b ha hb
    obtain ⟨f,hf,_⟩ := make a b ha (fun x => (x : ℝ) * (b/a))
      (by fun_prop) (fun _ _ h => mul_le_mul_of_nonneg_right h (by positivity))
      (zero_mul _) (by dsimp; field_simp)
    exact ⟨f,hf⟩
  · intro a b ha hb f g hf hg s hs hs'
    let l : Set.Icc (0 : ℝ) a := ⟨0, le_rfl, ha.le⟩
    let r : Set.Icc (0 : ℝ) a := ⟨a, ha.le, le_rfl⟩
    have ends (m : Set.Icc (0 : ℝ) a → Set.Icc (0 : ℝ) b) (h : Reparam a b m) :
        (m l).val = 0 ∧ (m r).val = b := by
      obtain ⟨x,hx⟩ := h.2.2 ⟨0, le_rfl, hb.le⟩
      obtain ⟨y,hy⟩ := h.2.2 ⟨b, hb.le, le_rfl⟩
      exact ⟨le_antisymm (by
          have h' : m l ≤ m x := h.2.1 x.property.1
          rw [hx] at h'
          exact h')
        (m l).property.1, le_antisymm (m r).property.2 (by
          have h' : m y ≤ m r := h.2.1 y.property.2
          rw [hy] at h'
          exact h')⟩
    refine make a b ha (fun x => (1-s) * (f x).val + s * (g x).val) ?_ ?_ ?_ ?_
    · exact (continuous_const.mul (continuous_subtype_val.comp hf.1)).add
        (continuous_const.mul (continuous_subtype_val.comp hg.1))
    · intro x y h
      exact add_le_add (mul_le_mul_of_nonneg_left (hf.2.1 h) (sub_nonneg.mpr hs'))
        (mul_le_mul_of_nonneg_left (hg.2.1 h) hs)
    · rw [(ends f hf).1, (ends g hg).1]
      ring
    · rw [(ends f hf).2, (ends g hg).2]
      ring
