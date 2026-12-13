import OMAStatements.S_mse_4781908
import Mathlib

/-!
The two copies of a dominating set are disjoint and each dominates.
Conversely, one of the two sets has size at most k, and projecting
it to the original graph preserves domination.
-/

open OMA.S_mse_4781908 in
theorem OMA.solution : type_of% @OMA.S_mse_4781908.main := by
  intro V _ G k
  constructor
  · rintro ⟨S, hS, hk⟩
    let T := fun b : Bool => S.image (fun v => (v, b))
    have hd (b : Bool) : dominates (doubled G) (T b) := by
      rintro ⟨v, c⟩
      obtain ⟨u, hu, huv⟩ := hS v
      refine ⟨(u, b), Finset.mem_image_of_mem _ hu, ?_⟩
      rcases huv with rfl | ha
      · by_cases h : b = c
        · exact Or.inl (by rw [h])
        · exact Or.inr (Or.inr ⟨rfl, h⟩)
      · exact Or.inr (Or.inl ha)
    have he : T false ∩ T true = ∅ := by
      ext x
      rcases x with ⟨v, b⟩
      cases b <;> simp [T]
    have hc (b : Bool) : (T b).card ≤ k := Finset.card_image_le.trans hk
    refine ⟨T false, T true, hd false, hd true, ?_⟩
    rw [he, Finset.card_empty]
    have hf := hc false
    have ht := hc true
    omega
  · rintro ⟨A, B, ha, hb, h⟩
    have project (C : Finset (V × Bool)) (hd : dominates (doubled G) C)
        (hc : C.card ≤ k) : ∃ S : Finset V, dominates G S ∧ S.card ≤ k := by
      refine ⟨C.image Prod.fst, ?_, Finset.card_image_le.trans hc⟩
      intro v
      obtain ⟨u, hu, huv⟩ := hd (v, false)
      refine ⟨u.1, Finset.mem_image_of_mem _ hu, ?_⟩
      rcases huv with rfl | ha' | he
      · exact Or.inl rfl
      · exact Or.inr ha'
      · exact Or.inl he.1
    by_cases hA : A.card ≤ k
    · exact project A ha hA
    · exact project B hb (by omega)
