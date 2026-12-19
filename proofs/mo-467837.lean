import OMAStatements.S_mo_467837
import Mathlib

/-!
The set `cut n δ` is the image of `doubleSlice n δ` under the linear automorphism of `Vec R`
swapping the coordinates `n` and `n + 1`. This swap maps unimodular lists to unimodular lists,
so it gives an order isomorphism between the frame posets of `cut n δ` with tail `t` and of
`doubleSlice n δ` with the swapped tail, hence a homeomorphism of the realizations. The
connectivity statements then follow from the hypothesis on `doubleSlice n δ`. Chain closure and
the size inequalities are direct.
-/

open OMA.S_mo_467837 in
theorem OMA.solution : type_of% @OMA.S_mo_467837.main := by
  refine ⟨?_, ?_⟩
  · intro R _ n sdim δ _
    dsimp only
    intro hB
    obtain ⟨σ, hσ⟩ : ∃ σ : Vec R ≃ₗ[Rᵐᵒᵖ] Vec R, ∀ v i, σ v i = v (Equiv.swap n (n + 1) i) :=
      ⟨Finsupp.domLCongr (Equiv.swap n (n + 1)), fun _ _ => rfl⟩
    have hσσ : ∀ v, σ (σ v) = v := by
      intro v
      ext i
      rw [hσ, hσ, Equiv.swap_apply_self]
    have hmm : ∀ l : List (Vec R), (l.map σ).map σ = l := by
      intro l
      induction l with
      | nil => rfl
      | cons a l ih => rw [List.map_cons, List.map_cons, hσσ, ih]
    have unimap : ∀ l : List (Vec R), Unimodular l → Unimodular (l.map σ) := by
      rintro l ⟨h1, h2⟩
      refine ⟨h1.map σ.injective, ?_⟩
      intro v hv
      obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hv
      obtain ⟨f, hf1, hf2⟩ := h2 w hw
      refine ⟨f.comp σ.symm.toLinearMap, ?_, ?_⟩
      · show f (σ.symm (σ w)) = 1
        rw [σ.symm_apply_apply, hf1]
      · intro x hx hxv
        obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
        show f (σ.symm (σ y)) = 0
        rw [σ.symm_apply_apply]
        exact hf2 y hy (fun h => hxv (by rw [h]))
    have hXB : ∀ v, v ∈ cut n δ → σ v ∈ doubleSlice n δ := by
      rintro v ⟨⟨h1, h2⟩, h3⟩
      refine ⟨?_, ?_, ?_⟩
      · rw [hσ, Equiv.swap_apply_left]
        exact h1
      · rw [hσ, Equiv.swap_apply_right]
        exact h3
      · intro i hi
        rw [hσ, Equiv.swap_apply_of_ne_of_ne (by omega) (by omega)]
        exact h2 i hi
    have hBX : ∀ v, v ∈ doubleSlice n δ → σ v ∈ cut n δ := by
      rintro v ⟨h1, h2, h3⟩
      refine ⟨⟨?_, ?_⟩, ?_⟩
      · rw [hσ, Equiv.swap_apply_right]
        exact h1
      · intro i hi
        rw [hσ, Equiv.swap_apply_of_ne_of_ne (by omega) (by omega)]
        exact h3 i hi
      · rw [hσ, Equiv.swap_apply_left]
        exact h2
    have memB : ∀ t s : List (Vec R), s ∈ FrameFamily (cut n δ) t →
        s.map σ ∈ FrameFamily (doubleSlice n δ) (t.map σ) := by
      rintro t s ⟨h1, h2, h3⟩
      refine ⟨fun h => h1 (List.map_eq_nil_iff.mp h), ?_, ?_⟩
      · intro v hv
        obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hv
        exact hXB w (h2 w hw)
      · rw [← List.map_append]
        exact unimap _ h3
    have memX : ∀ t s : List (Vec R), s ∈ FrameFamily (doubleSlice n δ) (t.map σ) →
        s.map σ ∈ FrameFamily (cut n δ) t := by
      rintro t s ⟨h1, h2, h3⟩
      refine ⟨fun h => h1 (List.map_eq_nil_iff.mp h), ?_, ?_⟩
      · intro v hv
        obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hv
        exact hBX w (h2 w hw)
      · have h4 := unimap _ h3
        rw [List.map_append, hmm] at h4
        exact h4
    have trans : ∀ (e : ℤ) (t : List (Vec R)),
        ConnectedThrough e (realization (FramePoset (doubleSlice n δ) (t.map σ))) →
        ConnectedThrough e (realization (FramePoset (cut n δ) t)) := by
      intro e t hQ
      have o : FramePoset (cut n δ) t ≃o FramePoset (doubleSlice n δ) (t.map σ) :=
        { toFun := fun s => ⟨s.val.map σ, memB t s.val s.property⟩
          invFun := fun s => ⟨s.val.map σ, memX t s.val s.property⟩
          left_inv := fun s => Subtype.ext (hmm s.val)
          right_inv := fun s => Subtype.ext (hmm s.val)
          map_rel_iff' := by
            intro a b
            constructor
            · intro h
              have h' : ((a.val.map σ).map σ).Sublist ((b.val.map σ).map σ) :=
                List.Sublist.map σ h
              rw [hmm, hmm] at h'
              exact h'
            · intro h
              exact (List.Sublist.map σ (show a.val.Sublist b.val from h) :
                (a.val.map σ).Sublist (b.val.map σ)) }
      have hom : realization (FramePoset (doubleSlice n δ) (t.map σ)) ≃ₜ
          realization (FramePoset (cut n δ) t) :=
        TopCat.homeoOfIso (SSet.toTop.mapIso (PartOrd.nerveFunctor.mapIso
          (PartOrd.Iso.mk (α := PartOrd.of (FramePoset (doubleSlice n δ) (t.map σ)))
            (β := PartOrd.of (FramePoset (cut n δ) t)) o.symm)))
      obtain ⟨hQ1, hQ2⟩ := hQ
      refine ⟨fun he => ⟨hom (hQ1 he).some⟩, fun j hj f => ?_⟩
      let g : C(realization (FramePoset (doubleSlice n δ) (t.map σ)),
          realization (FramePoset (cut n δ) t)) := ⟨hom, hom.continuous⟩
      let gi : C(realization (FramePoset (cut n δ) t),
          realization (FramePoset (doubleSlice n δ) (t.map σ))) := ⟨hom.symm, hom.symm.continuous⟩
      have h1 := (hQ2 j hj (gi.comp f)).comp_right g
      have h2 : g.comp (gi.comp f) = f := by
        ext x
        exact hom.apply_symm_apply (f x)
      rw [h2] at h1
      exact h1
    have hnil : Unimodular ([] : List (Vec R)) := ⟨List.nodup_nil, fun v hv => by simp at hv⟩
    refine ⟨?_, ?_, ?_⟩
    · rintro s ⟨-, hs2, hs3⟩ t ht hts
      refine ⟨ht, fun v hv => hs2 v (hts.subset hv), ?_⟩
      rw [List.append_nil] at hs3 ⊢
      obtain ⟨hn, hf⟩ := hs3
      refine ⟨hn.sublist hts, fun v hv => ?_⟩
      obtain ⟨f, hf1, hf2⟩ := hf v (hts.subset hv)
      exact ⟨f, hf1, fun w hw hwv => hf2 w (hts.subset hw) hwv⟩
    · have h0 := hB [] hnil
      rw [List.length_nil, Nat.cast_zero, sub_zero] at h0
      exact trans _ [] h0
    · intro s _
      obtain ⟨-, -, hs3⟩ := s.property
      rw [List.append_nil] at hs3
      have h0 := hB (s.val.map σ) (unimap _ hs3)
      rw [List.length_map] at h0
      exact trans _ _ h0
  · intro n k
    have h1 : inductionSize n k true = 2 * (n : ℤ) - k + 1 := rfl
    have h2 : inductionSize (n + 1) 0 false = 2 * ((n + 1 : ℕ) : ℤ) - ((0 : ℕ) : ℤ) + 0 := rfl
    have h3 : inductionSize n k false = 2 * (n : ℤ) - k + 0 := rfl
    have h4 : inductionSize n 0 true = 2 * (n : ℤ) - ((0 : ℕ) : ℤ) + 1 := rfl
    rw [h1, h2, h3, h4]
    constructor <;> omega
