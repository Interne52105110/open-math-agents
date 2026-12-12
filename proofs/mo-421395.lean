import OMAStatements.S_mo_421395
import Mathlib

/-!
The sorted enumeration recovers the shifted entries uniquely. Conversely its
values minus their indices form a weakly increasing sequence in the rectangle.
-/

open OMA.S_mo_421395 in
theorem OMA.solution : type_of% @OMA.S_mo_421395.main := by
  intro k n hkn
  let L := {l : Fin k → ℕ // (∀ i, l i ≤ n - k) ∧ Antitone l}
  let f (l : L) (i : Fin k) : Fin n :=
    ⟨l.val i.rev + i.val, by have := l.property.1 i.rev; omega⟩
  have mono (l : L) : StrictMono (f l) := by
    intro i j hij
    have hr : j.rev ≤ i.rev := by simp only [Fin.le_def, Fin.val_rev]; omega
    have := l.property.2 hr
    change l.val i.rev + i.val < l.val j.rev + j.val
    omega
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · intro a b hab
    have he : Finset.univ.image (f a) = Finset.univ.image (f b) := congrArg Subtype.val hab
    have hr : Set.range (f a) = Set.range (f b) := by
      rw [← Set.image_univ, ← Set.image_univ, ← Finset.coe_univ, ← Finset.coe_image,
        ← Finset.coe_image, he]
    have hf := (mono a).range_inj (mono b) |>.mp hr
    apply Subtype.ext
    funext i
    have hv := congrArg Fin.val (congrFun hf i.rev)
    simpa [f] using hv
  · rintro ⟨s,hs⟩
    let g := s.orderEmbOfFin hs
    have gap (i j : Fin k) (h : i ≤ j) :
        (g i).val + j.val ≤ (g j).val + i.val := by
      obtain ⟨j,hj⟩ := j
      change i.val ≤ j at h
      induction j, h using Nat.le_induction with
      | base => exact le_rfl
      | succ j h ih =>
        have he := ih (by omega)
        have ht : g ⟨j,by omega⟩ < g ⟨j+1,hj⟩ := g.strictMono (by simp)
        simp only [Fin.lt_def] at ht
        change (g i).val + j ≤ (g ⟨j, by omega⟩).val + i.val at he
        change (g i).val + (j+1) ≤ (g ⟨j+1,hj⟩).val + i.val
        omega
    have lower (i : Fin k) : i.val ≤ (g i).val := by
      have hk := i.isLt
      have h := gap ⟨0,by omega⟩ i (Nat.zero_le _)
      simp only at h
      omega
    let l := fun i : Fin k => (g i.rev).val - i.rev.val
    have hl : ∀ i, l i ≤ n - k := by
      intro i
      have hk := i.isLt
      have h := gap i.rev ⟨k-1,by omega⟩ (by simp only [Fin.le_def]; omega)
      simp only at h
      unfold l
      omega
    have ha : Antitone l := by
      intro i j hij
      have := gap j.rev i.rev (by simp only [Fin.le_def, Fin.val_rev]; omega)
      unfold l
      omega
    let a : L := ⟨l,hl,ha⟩
    refine ⟨a, Subtype.ext ?_⟩
    change Finset.univ.image (f a) = s
    have he : f a = g := by
      funext i
      apply Fin.ext
      change (g i.rev.rev).val - i.rev.rev.val + i.val = (g i).val
      rw [Fin.rev_rev, Nat.sub_add_cancel (lower i)]
    rw [he, ← Finset.coe_inj, Finset.coe_image, Finset.coe_univ, Set.image_univ]
    exact Finset.range_orderEmbOfFin s hs
  · rw [Finset.card_powersetCard, Finset.card_fin]
