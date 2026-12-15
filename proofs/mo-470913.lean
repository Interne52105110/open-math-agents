import OMAStatements.S_mo_470913
import Mathlib

/-!
Use the intermediate value property on each cell. Boundaries preserve support in closed sets,
so the two descriptions of the new cycle put it on the common level.
-/

open OMA.S_mo_470913 in
theorem OMA.solution : type_of% @OMA.S_mo_470913.main := by
  classical
  intro X _ A B C U V D d f T t c z w hf ht hT ha hF hd hc hz hz' hw
  have bd (l : A →₀ ℤ) (s : Set X) (hs : IsClosed s) (hl : Inside U l s) :
      Inside V (D l) s := by
    intro b hb x hx
    by_contra hn
    apply hb
    rw [← Finsupp.sum_single l, Finsupp.sum, map_sum, Finsupp.finsetSum_apply]
    apply Finset.sum_eq_zero
    intro a h
    have e : D (Finsupp.single a 1) b = 0 := by
      by_contra he
      exact hn (closure_minimal (hl a (Finsupp.mem_support_iff.mp h)) hs (hF a b he hx))
    have ee : Finsupp.single a (l a) = l a • (Finsupp.single a 1 : A →₀ ℤ) := by
      ext k
      simp [Finsupp.single_apply]
    rw [ee, map_zsmul, Finsupp.smul_apply, e, smul_zero]
  refine ⟨⟨?_,?_⟩, ?_, ?_⟩
  · intro a h
    by_contra hn
    exact h (Finsupp.filter_apply_neg _ _ hn)
  · intro a h x hx
    change t ≤ f x
    by_contra! hn
    apply h
    rw [Finsupp.sub_apply, lowerCut, Finsupp.filter_apply_pos, sub_self]
    intro y hy
    change f y ≤ t
    by_contra! hgt
    have e := (ha a).1.intermediate_value hx hy hf.continuousOn
      (show t ∈ Set.Icc (f x) (f y) from ⟨hn.le, hgt.le⟩)
    exact hgt.ne ((ha a).2 e y hy).symm
  · intro l hl
    have eq : D (c-l) = w - (D l + z) := by rw [map_sub,hc]; abel
    refine ⟨?_, by rw [map_add,hd,hz,add_zero], by abel, eq⟩
    intro b h x hx
    change f x = t
    apply le_antisymm
    · by_cases e : z b = 0
      · exact bd l _ (isClosed_le hf continuous_const) hl.1 b
          (by simpa [e] using h) hx
      · exact (show f x = 0 from hz' b e hx).trans_le ht
    · by_cases e : w b = 0
      · exact bd (c-l) _ (isClosed_le continuous_const hf) hl.2 b
          (by rw [eq,Finsupp.sub_apply,e,zero_sub,neg_ne_zero]; exact h) hx
      · exact hT.trans_eq (show f x = T from hw b e hx).symm
  · intro s l r h hl hr
    refine ⟨?_, by rw [map_sub]; abel⟩
    intro a ha' x hx
    rw [Finsupp.sub_apply] at ha'
    have low : s ≤ f x := by
      by_cases e : (c-l) a = 0
      · rw [Finsupp.sub_apply] at e
        exact h.trans (hr.2 a (by rw [Finsupp.sub_apply]; omega) hx)
      exact hl.2 a e hx
    refine ⟨low,?_⟩
    by_cases e : r a = 0
    · exact le_trans (show f x ≤ s from hl.1 a (by omega) hx) h
    exact hr.1 a e hx
