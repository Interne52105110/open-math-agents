import OMAStatements.S_mo_339690
import Mathlib

/-!
Test characters on the generator and its half-period. Split each row into two sums and bound reduced forms by three times the leading coefficient squared.
-/

open OMA.S_mo_339690 in
theorem OMA.solution : type_of% @OMA.S_mo_339690.main := by
  have necessary (G : Type) [AddCommGroup G] (ψ : G →+ ZMod 2) (χ : G →+ ZMod 4)
      (h : IsDual4Lift ψ χ) : VanishesOnTwoTorsion ψ := by
    intro x e
    have a := h x
    rw [← map_add,e,map_zero] at a
    exact (show ∀ z : ZMod 2, (0 : ZMod 4) = embed2 z → z = 0 by decide) _ a
  have two (x : ZMod 2) : x = 0 ∨ x = 1 := (by decide : ∀ z : ZMod 2, z = 0 ∨ z = 1) x
  have bound (D a b c : ℤ) (hd : D ≤ 56) (h : IsReducedForm D a b c) : a ≤ 4 := by
    obtain ⟨e,p,q,r,s,_⟩ := h
    by_contra! h
    have t : 5 ≤ a := by omega
    nlinarith [mul_nonneg (sub_nonneg.mpr s) (show 0 ≤ a+b by omega)]
  refine ⟨⟨necessary,?_,?_,?_⟩,?_,⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩,?_,?_,?_⟩
  · intro m hm ψ
    let _ : NeZero m := ⟨by omega⟩
    have val (n : ℕ) : ψ n = (n : ZMod 2) * ψ 1 := by
      simpa only [nsmul_eq_mul,mul_one] using map_nsmul ψ n (1 : ZMod m)
    constructor
    · rintro ⟨χ,h⟩
      exact necessary _ ψ χ h
    intro h
    rcases two (ψ 1) with e | e
    · refine ⟨0,?_⟩
      intro x
      rw [← ZMod.natCast_zmod_val x,val,e,mul_zero,map_zero]
      exact zero_add _
    · have eq (n : ℕ) : ψ n = n := by rw [val,e,mul_one]
      have d : 2 ∣ m := (ZMod.natCast_eq_zero_iff m 2).mp (by
        rw [← eq m,ZMod.natCast_self,map_zero])
      have a := h ((m/2 : ℕ) : ZMod m) (by
        rw [← Nat.cast_add,show m/2+m/2=m by omega,ZMod.natCast_self])
      rw [eq,ZMod.natCast_eq_zero_iff] at a
      have b : 4 ∣ m := by omega
      let f := ZMod.castHom b (ZMod 4)
      refine ⟨f.toAddMonoidHom,?_⟩
      intro x
      change f x + f x = embed2 (ψ x)
      rw [← ZMod.natCast_zmod_val x,map_natCast,eq]
      have t := map_nsmul embed2 x.val (1 : ZMod 2)
      rw [nsmul_eq_mul,mul_one,nsmul_eq_mul,show embed2 1 = 2 by decide] at t
      rw [t,mul_two]
  · intro A B _ _ ψ
    constructor
    · rintro ⟨χ,h⟩
      exact ⟨⟨χ.comp (AddMonoidHom.inl A B),fun x => h (x,0)⟩,
        ⟨χ.comp (AddMonoidHom.inr A B),fun x => h (0,x)⟩⟩
    · rintro ⟨⟨f,h⟩,g,k⟩
      refine ⟨f.coprod g,?_⟩
      rintro ⟨x,y⟩
      change f x + g y + (f x + g y) = embed2 (ψ (x,y))
      rw [add_add_add_comm,h x,k y,← map_add,AddMonoidHom.comp_apply,
        AddMonoidHom.comp_apply,← map_add]
      simp
  · intro m _
    constructor
    · rintro ⟨χ,h⟩
      obtain ⟨x,e⟩ := h 1
      have a := map_nsmul χ m x
      rw [e,nsmul_eq_mul,nsmul_eq_mul,ZMod.natCast_self,zero_mul,map_zero,mul_one] at a
      exact (ZMod.natCast_eq_zero_iff m 4).mp a.symm
    · exact fun d => ⟨(ZMod.castHom d (ZMod 4)).toAddMonoidHom,ZMod.castHom_surjective d⟩
  · intro t R h
    have row (i : Fin t) : ∑ j, R i j = 0 := by
      rw [← Finset.add_sum_erase _ (R i) (Finset.mem_univ i),← h i]
      exact (show ∀ x : ZMod 2, x+x=0 by decide) _
    refine ⟨row,?_,?_⟩
    · funext i
      simpa [Matrix.mulVec,dotProduct] using row i
    intro v
    have eq (i : Fin t) : R.mulVec v i = ∑ j ∈ Finset.univ.filter (fun j => v j = 1), R i j := by
      rw [Finset.sum_filter]
      unfold Matrix.mulVec dotProduct
      apply Finset.sum_congr rfl
      intro j _
      rcases two (v j) with a | a <;> simp [a]
    have other (i : Fin t) :
        (∑ j ∈ Finset.univ.filter (fun j => v j = 0), R i j) + R.mulVec v i = 0 := by
      rw [eq,Finset.sum_filter,Finset.sum_filter,← Finset.sum_add_distrib]
      refine Eq.trans ?_ (row i)
      apply Finset.sum_congr rfl
      intro j _
      rcases two (v j) with a | a <;> simp [a]
    constructor
    · rintro ⟨a,b⟩
      funext i
      rcases two (v i) with e | e
      · exact (eq i).trans (a i e)
      · have d := other i
        rwa [b i e,zero_add] at d
    · intro a
      constructor
      · intro i _
        rw [← eq,a]; rfl
      · intro i _
        have d := other i
        rw [a,Pi.zero_apply,add_zero] at d
        exact d
  · intro a b c
    constructor
    · intro h
      have u := bound 15 a b c (by decide) h
      obtain ⟨e,p,q,r,s,t⟩ := h
      simp only [Prod.mk.injEq]
      interval_cases a <;> interval_cases b <;> norm_num at e <;> omega
    · simp only [Prod.mk.injEq]
      rintro (⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩) <;> norm_num [IsReducedForm]
  · decide
  · decide
  · intro a b c
    constructor
    · intro h
      have u := bound 20 a b c (by decide) h
      obtain ⟨e,p,q,r,s,t⟩ := h
      simp only [Prod.mk.injEq]
      interval_cases a <;> interval_cases b <;> norm_num at e <;> omega
    · simp only [Prod.mk.injEq]
      rintro (⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩) <;> norm_num [IsReducedForm]
  · decide
  · intro a b c
    constructor
    · intro h
      have u := bound 39 a b c (by decide) h
      obtain ⟨e,p,q,r,s,t⟩ := h
      simp only [Prod.mk.injEq]
      interval_cases a <;> interval_cases b <;> norm_num at e <;> omega
    · simp only [Prod.mk.injEq]
      rintro (⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩) <;> norm_num [IsReducedForm]
  · exact ⟨6,by decide⟩
  · exact ⟨1,by decide⟩
  · intro a b c
    constructor
    · intro h
      have u := bound 56 a b c (by decide) h
      obtain ⟨e,p,q,r,s,t⟩ := h
      simp only [Prod.mk.injEq]
      interval_cases a <;> interval_cases b <;> norm_num at e <;> omega
    · simp only [Prod.mk.injEq]
      rintro (⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩) <;> norm_num [IsReducedForm]
  · exact ⟨1,by decide⟩
  · decide
  · rintro p _ hp _ ha ⟨x,rfl⟩
    rw [← pow_mul,show 4*((p-1)/4) = p-1 by omega]
    exact ZMod.pow_card_sub_one_eq_one (fun e => ha (by rw [e]; norm_num))
  · decide
  · exact ⟨by decide,18,by decide⟩