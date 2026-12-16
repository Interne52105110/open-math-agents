import OMAStatements.S_mo_505913
import Mathlib

/-!
Identify the kernel by projection and the orthogonal by restriction.
Two coordinate tests give the divisibility conditions, so residues classify the cosets.
-/

open OMA.S_mo_505913 in
theorem OMA.solution : type_of% @OMA.S_mo_505913.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro X _ A B
    refine ⟨⟨fun p => ⟨p.val.1.val, p.val.1.property, ?_⟩,
      fun x => ⟨(⟨x.val, x.property.1⟩, ⟨-x.val, B.neg_mem x.property.2⟩), add_neg_cancel _⟩,
      ?_, fun _ => rfl⟩⟩
    · rw [eq_neg_of_add_eq_zero_left p.property]
      exact B.neg_mem p.val.2.property
    · intro p
      exact Subtype.ext (Prod.ext rfl (Subtype.ext (neg_eq_of_add_eq_zero_right p.property)))
  · intro Λ _ E A h
    have sub (a x y : Λ) : E.eval a (x - y) = E.eval a x - E.eval a y := by
      rw [eq_sub_iff_add_eq, ← E.add_right, sub_add_cancel]
    have iff' (x : Λ) : sumSublattice A (orthSublattice E A) x ↔
        InPolarizationImage E A (restrictForm E A x) := by
      constructor
      · rintro ⟨a,b,ha,hb,rfl⟩
        refine ⟨a, ha, ?_⟩
        funext z
        simp [restrictForm, E.add_right, hb z.val z.property]
      · rintro ⟨a,ha,e⟩
        refine ⟨a,x-a,ha,?_,add_sub_cancel _ _⟩
        intro z hz
        rw [sub, sub_eq_zero]
        exact (congrFun e ⟨z,hz⟩).symm
    refine ⟨?_, ?_, iff', ?_⟩
    · intro x hx ho
      apply h x hx
      intro y hy
      have e := E.alt (x+y)
      rw [E.add_left, E.add_right, E.add_right, E.alt, E.alt, ho y hy] at e
      omega
    · intro x
      exact ⟨fun e a ha => congrFun e ⟨a,ha⟩, fun ho => funext fun a => ho _ a.property⟩
    · intro sur
      constructor
      · intro f hf
        obtain ⟨x,rfl⟩ := sur f hf
        exact ⟨x,rfl,(iff' x).symm⟩
      · intro x y
        rw [iff']
        exact iff_of_eq (congrArg (InPolarizationImage E A) (funext fun a => (sub a.val x y).symm))
  · intro d hd
    have crit (v : Z4) : sumAdBd d v ↔ ((d : Int) ∣ v.2.1 ∧ (d : Int) ∣ v.2.2.2) := by
      constructor
      · rintro ⟨a,b,⟨ha,hz⟩,hb,rfl⟩
        have e := hb (1,0,0,0) (by simp [sublatticeAd])
        have f := hb (0,d,1,0) (by simp [sublatticeAd])
        simp [stdSymplectic] at e f
        refine ⟨⟨a.2.2.1, ?_⟩, ⟨b.1, ?_⟩⟩ <;> simp [z4Add, ha, hz, e]
        omega
      · rintro ⟨⟨k,hk⟩,⟨l,hl⟩⟩
        refine ⟨(v.1-l,v.2.1,k,0),(l,0,v.2.2.1-k,v.2.2.2),⟨hk,rfl⟩,?_,?_⟩
        · rintro a ⟨ha,hz⟩
          simp [stdSymplectic, ha, hz, hl, mul_assoc]
          ring
        · simp [z4Add]
    have res (x : ℤ) : ∃ i : Fin d, (d : ℤ) ∣ x + -(i.val : ℤ) := by
      have h := Int.emod_nonneg x (by omega : (d : ℤ) ≠ 0)
      have t := Int.emod_lt_of_pos x (by omega : (0 : ℤ) < d)
      refine ⟨⟨(x % d).toNat, by omega⟩, x / d, ?_⟩
      dsimp
      have := Int.emod_add_mul_ediv x d
      omega
    refine ⟨crit,?_,?_⟩
    · intro v
      obtain ⟨i,hi⟩ := res v.2.1
      obtain ⟨j,hj⟩ := res v.2.2.2
      exact ⟨(i,j),(crit _).mpr ⟨hi,hj⟩⟩
    · have uniq (i j : Fin d) (e : (d : ℤ) ∣ (i.val : ℤ) + -(j.val : ℤ)) : i = j := by
        obtain ⟨k,hk⟩ := e
        have hi : (i.val : ℤ) < d := by omega
        have hj : (j.val : ℤ) < d := by omega
        rcases lt_trichotomy k 0 with h|h|h
        · nlinarith
        · subst k
          simp at hk
          omega
        · nlinarith
      intro p q h
      exact Prod.ext (uniq _ _ ((crit _).mp h).1) (uniq _ _ ((crit _).mp h).2)
  · intro d hd
    constructor
    · intro v
      refine ⟨(v.1,v.2.1,0,0),(0,0,v.2.2.1,v.2.2.2),⟨rfl,rfl⟩,?_,by simp [z4Add]⟩
      rintro a ⟨ha,hb⟩
      simp [scaledSymplectic, stdSymplectic, ha, hb]
    · rintro ⟨a,_,h⟩
      have e := h (0,1,0,0) ⟨rfl,rfl⟩
      exact (by omega : (d : ℤ) ≠ 1) (by
        have t : (d : ℤ) ∣ 1 := ⟨_, e.symm⟩
        have := Int.le_of_dvd (by decide : (0 : ℤ) < 1) t
        omega)
