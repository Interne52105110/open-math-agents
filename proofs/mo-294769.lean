import OMAStatements.S_mo_294769
import Mathlib

/-!
The effective sum has degree zero on every witness list.
Nonnegativity forces each summand to vanish, including the specified point.
-/

open OMA.S_mo_294769 in
theorem OMA.solution : type_of% @OMA.S_mo_294769.main := by
  intro g S M C f pt family cs cm hp hk ht lin closed imageClosed
  have point (s) : pt s = (C s).pt := by
    funext p
    by_cases h : p = (C s).mark
    · rw [h, (hp s).1, (C s).ptMark]
    · rw [(hp s).2 p h, (C s).ptOther p h]
  let A (n : Nat) : Divs C := fun s p => ((n:Int)+1) * ((C s).K p - (2*g-2)*pt s p)
  have fam (n) : family (A n) := by
    have eq : A n = fun s p => ((n:Int)+1)*(C s).K p + (-((n:Int)+1)*(2*g-2))*pt s p := by
      funext s p
      dsimp [A]
      ring
    rw [eq]
    exact lin _ _ hk ht _ _
  refine ⟨fun n => image f (sectionExists C (A n)),
    fun n => imageClosed _ (closed _ (fam n)), ?_⟩
  intro x
  constructor
  · rintro ⟨n,s,hs,F,hF,h⟩
    refine ⟨s,hs,n,F,hF,?_⟩
    intro p
    obtain ⟨l,hl,hk',hf,ht'⟩ := (C s).degrees F hF p
    let D := fun q => A n s q + F q
    have sum (r : List (C s).P) : total D r =
        ((n:Int)+1)*(total (C s).K r - (2*g-2)*total (pt s) r) + total F r := by
      induction r with
      | nil => simp [total]
      | cons q r ih => rw [total,ih,total,total,total]; dsimp [D,A]; ring
    have bound (r : List (C s).P) : 0 ≤ total D r ∧ (p ∈ r → D p ≤ total D r) := by
      induction r with
      | nil => simp [total]
      | cons q r ih =>
        rw [total]
        have hq : 0 ≤ D q := h q
        refine ⟨add_nonneg hq ih.1, ?_⟩
        intro hm
        rcases List.mem_cons.mp hm with e | e
        · rw [e]; exact le_add_of_nonneg_right ih.1
        · exact (ih.2 e).trans (le_add_of_nonneg_left hq)
    have le := (bound l).2 hl
    rw [sum,point,hk',ht',hf] at le
    simp only [mul_one,sub_self,mul_zero,add_zero] at le
    exact eq_neg_of_add_eq_zero_left (le_antisymm le (h p))
  · rintro ⟨s,hs,n,F,hF,h⟩
    exact ⟨n,s,hs,F,hF,fun p => by dsimp [A]; rw [h,neg_add_cancel]⟩
