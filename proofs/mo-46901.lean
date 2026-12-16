import OMAStatements.S_mo_46901
import Mathlib

/-!
Normalize each triple by its common divisor. The resulting branch counts are pairwise coprime divisors and their parity follows from the branch sum. Add the genus formulas and use the Chinese remainder theorem for gluing.
-/

open OMA.S_mo_46901 in
theorem OMA.solution : type_of% @OMA.S_mo_46901.main := by
  have triple (n x y z : ℕ) (hn : 0 < n)
      (rel : ∀ t, t ∣ n → (t ∣ z ↔ t ∣ x+y))
      (conn : Nat.gcd (Nat.gcd n x) y = 1) :
      2 * ((n+2-(Nat.gcd n x + Nat.gcd n y + Nat.gcd n z))/2) +
        (Nat.gcd n x + Nat.gcd n y + Nat.gcd n z) = n+2 := by
    have unit (t : ℕ) (h : t ∣ n) (a : t ∣ x) (b : t ∣ y) : t = 1 :=
      Nat.eq_one_of_dvd_one (conn ▸ Nat.dvd_gcd (Nat.dvd_gcd h a) b : t ∣ 1)
    have xy : Nat.Coprime (Nat.gcd n x) (Nat.gcd n y) := by
      unfold Nat.Coprime
      let t := Nat.gcd (Nat.gcd n x) (Nat.gcd n y)
      have a : t ∣ n ∧ t ∣ x := Nat.dvd_gcd_iff.mp (Nat.gcd_dvd_left _ _)
      have b : t ∣ y := (Nat.dvd_gcd_iff.mp (Nat.gcd_dvd_right _ _)).2
      exact unit t a.1 a.2 b
    have xz : Nat.Coprime (Nat.gcd n x) (Nat.gcd n z) := by
      let t := Nat.gcd (Nat.gcd n x) (Nat.gcd n z)
      have a : t ∣ n ∧ t ∣ x := Nat.dvd_gcd_iff.mp (Nat.gcd_dvd_left _ _)
      have b : t ∣ z := (Nat.dvd_gcd_iff.mp (Nat.gcd_dvd_right _ _)).2
      exact unit t a.1 a.2 ((Nat.dvd_add_right a.2).mp ((rel t a.1).mp b))
    have yz : Nat.Coprime (Nat.gcd n y) (Nat.gcd n z) := by
      let t := Nat.gcd (Nat.gcd n y) (Nat.gcd n z)
      have a : t ∣ n ∧ t ∣ y := Nat.dvd_gcd_iff.mp (Nat.gcd_dvd_left _ _)
      have b : t ∣ z := (Nat.dvd_gcd_iff.mp (Nat.gcd_dvd_right _ _)).2
      exact unit t a.1 ((Nat.dvd_add_left a.2).mp ((rel t a.1).mp b)) a.2
    have hd := (xz.mul_left yz).mul_dvd_of_dvd_of_dvd
      (xy.mul_dvd_of_dvd_of_dvd (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_left _ _))
      (Nat.gcd_dvd_left _ _)
    have hp := Nat.le_of_dvd hn hd
    have aux (a b : ℕ) (ha : 0 < a) (hb : 0 < b) : a+b ≤ a*b+1 := by
      nlinarith
    have a := Nat.gcd_pos_of_pos_left x hn
    have b := Nat.gcd_pos_of_pos_left y hn
    have c := Nat.gcd_pos_of_pos_left z hn
    have h := aux _ _ a b
    have j := aux _ _ (Nat.mul_pos a b) c
    have e (u : ℕ) : 2 ∣ Nat.gcd n u ↔ 2 ∣ n ∧ 2 ∣ u := Nat.dvd_gcd_iff
    have ex := e x
    have ey := e y
    have ez := e z
    by_cases hn2 : 2 ∣ n
    · have := rel 2 hn2
      omega
    · omega
  have comp (n x y z k s g : ℕ) (hn : 0 < n)
      (rel : ∀ t, t ∣ n → (t ∣ z ↔ t ∣ x+y))
      (hk : Nat.gcd (Nat.gcd n x) y = k)
      (hs : s = Nat.gcd n x / k + Nat.gcd n y / k + Nat.gcd n z / k)
      (hg : g = (n/k+2-s)/2) :
      0 < k ∧ 0 < n/k ∧ 2*g+s = n/k+2 ∧
      k*(2*g) + (Nat.gcd n x + Nat.gcd n y + Nat.gcd n z) = n+2*k ∧
      k*(n/k) = n ∧ k*(Nat.gcd n x/k) = Nat.gcd n x ∧
      k*(Nat.gcd n z/k) = Nat.gcd n z := by
    have pk : 0 < k := hk ▸ Nat.gcd_pos_of_pos_left y (Nat.gcd_pos_of_pos_left x hn)
    have h : k ∣ Nat.gcd n x ∧ k ∣ y := Nat.dvd_gcd_iff.mp (dvd_of_eq hk.symm)
    have ⟨hnk,hx⟩ := Nat.dvd_gcd_iff.mp h.1
    have hz := (rel k hnk).mpr (dvd_add hx h.2)
    obtain ⟨N,rfl⟩ := hnk
    obtain ⟨X,rfl⟩ := hx
    obtain ⟨Y,rfl⟩ := h.2
    obtain ⟨Z,rfl⟩ := hz
    have pn : 0 < N := Nat.pos_of_mul_pos_left hn
    rw [Nat.gcd_mul_left, Nat.gcd_mul_left] at hk
    have ho := Nat.eq_of_mul_eq_mul_left pk (hk.trans (Nat.mul_one k).symm)
    have hl (t : ℕ) (ht : t ∣ N) : t ∣ Z ↔ t ∣ X+Y := by
      have := rel (k*t) (Nat.mul_dvd_mul_left k ht)
      rwa [← Nat.mul_add, Nat.mul_dvd_mul_iff_left pk, Nat.mul_dvd_mul_iff_left pk] at this
    have H := triple N X Y Z pn hl ho
    simp only [Nat.gcd_mul_left,Nat.mul_div_cancel_left _ pk] at hs hg ⊢
    rw [hg,hs]
    refine ⟨pk,pn,H,?_,by trivial,by trivial,by trivial⟩
    nlinarith only [congrArg (k * ·) H]
  have both (C : CyclicCover4) :
      (0 < outerCompCount C ∧ 0 < bubbleCompCount C ∧ 0 < nodeCount C ∧
        outerCompCount C ∣ nodeCount C ∧ bubbleCompCount C ∣ nodeCount C ∧
        Nat.Coprime (outerCompCount C) (bubbleCompCount C)) ∧
      (2*smoothGenus C + smoothMarkedCount C = 2*C.N+2 ∧
        arithmeticGenus C = (smoothGenus C : ℤ)) ∧
      (2*outerCompGenus C + outerMarkedSpecial C = outerDeg C+2 ∧ 0 < outerDeg C ∧
        2*bubbleCompGenus C + bubbleMarkedSpecial C = bubbleDeg C+2 ∧ 0 < bubbleDeg C) ∧
      ((0 < dmEulerChar (outerCompGenus C) (outerUnmarkedSpecial C) ↔
        Nat.gcd C.N C.b + Nat.gcd C.N C.d < C.N) ∧
       (0 < dmEulerChar (bubbleCompGenus C) (bubbleUnmarkedSpecial C) ↔
        Nat.gcd C.N C.a + Nat.gcd C.N C.c < C.N)) := by
    have hn : 0 < C.N := by have := C.hN; omega
    have pn : 0 < nodeCount C := Nat.gcd_pos_of_pos_left _ hn
    have od : outerCompCount C ∣ nodeCount C := Nat.gcd_dvd_left _ _
    have bd : bubbleCompCount C ∣ nodeCount C := by
      have h := Nat.gcd_dvd_left (Nat.gcd C.N C.a) C.c
      obtain ⟨n,a⟩ := Nat.dvd_gcd_iff.mp h
      exact Nat.dvd_gcd n (dvd_add a (Nat.gcd_dvd_right _ _))
    have co : Nat.Coprime (outerCompCount C) (bubbleCompCount C) := by
      unfold Nat.Coprime
      apply Nat.eq_one_of_dvd_one
      rw [← C.hconn]
      have h := Nat.gcd_dvd_left (outerCompCount C) (bubbleCompCount C)
      have j := Nat.gcd_dvd_right (outerCompCount C) (bubbleCompCount C)
      exact Nat.dvd_gcd (Nat.dvd_gcd_iff.mp j).1
        (Nat.dvd_gcd (Nat.dvd_gcd_iff.mp h).2 (Nat.dvd_gcd_iff.mp j).2)
    have rel (t : ℕ) (ht : t ∣ C.N) : t ∣ C.d ↔ t ∣ C.a+C.c+C.b := by
      have h := ht.trans C.hsum
      rw [show C.a+C.b+C.c = C.a+C.c+C.b by omega] at h
      exact ⟨fun e => (Nat.dvd_add_left e).mp h,fun e => (Nat.dvd_add_right e).mp h⟩
    obtain ⟨op,opd,oe,os,_,om,_⟩ := comp C.N (C.a+C.c) C.b C.d (outerCompCount C)
      (outerMarkedSpecial C) (outerCompGenus C) hn rel rfl rfl rfl
    obtain ⟨bp,bpd,be,bs,_,_,bm⟩ := comp C.N C.a C.c (C.a+C.c) (bubbleCompCount C)
      (bubbleMarkedSpecial C) (bubbleCompGenus C) hn (fun _ _ => Iff.rfl) rfl
      (by unfold bubbleMarkedSpecial nodeCount; omega) rfl
    refine ⟨⟨op,bp,pn,od,bd,co⟩, ?_, ⟨oe,opd,be,bpd⟩, ?_, ?_⟩
    · unfold smoothGenus smoothMarkedCount arithmeticGenus nodeCount
      rw [mul_left_comm (outerCompCount C) 2] at os
      rw [mul_left_comm (bubbleCompCount C) 2] at bs
      have bound := Nat.le_of_dvd pn (co.mul_dvd_of_dvd_of_dvd od bd)
      unfold nodeCount at bound
      have : outerCompCount C + bubbleCompCount C ≤ outerCompCount C * bubbleCompCount C + 1 := by
        nlinarith only [op,bp]
      push_cast
      omega
    · unfold dmEulerChar outerUnmarkedSpecial nodeCount
      rw [show Nat.gcd C.N C.b + Nat.gcd C.N C.d < C.N ↔
          2 < 2 * outerCompGenus C + Nat.gcd C.N (C.a+C.c) / outerCompCount C by
            conv_rhs => rw [← Nat.mul_lt_mul_left op,mul_add,om]
            rw [mul_comm (outerCompCount C) 2]; omega]
      omega
    · unfold dmEulerChar bubbleUnmarkedSpecial nodeCount
      rw [show Nat.gcd C.N C.a + Nat.gcd C.N C.c < C.N ↔
          2 < 2 * bubbleCompGenus C + Nat.gcd C.N (C.a+C.c) / bubbleCompCount C by
            conv_rhs => rw [← Nat.mul_lt_mul_left bp,mul_add,bm]
            rw [mul_comm (bubbleCompCount C) 2]; omega]
      omega
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro C
    have := (both C).2.1.1
    have := C.hN
    unfold dmEulerChar
    omega
  · intro C
    obtain ⟨⟨op,bp,pn,od,bd,co⟩,⟨_,eq⟩,⟨oe,_,be,_⟩,_⟩ := both C
    have hd := co.mul_dvd_of_dvd_of_dvd od bd
    refine ⟨od,bd,hd,co,⟨op,bp,pn,?_⟩,by omega,by omega,by omega,by omega,eq⟩
    intro i j hi hj
    let e := Nat.chineseRemainder co i j
    exact ⟨e.val,lt_of_lt_of_le (Nat.chineseRemainder_lt_mul co i j op.ne' bp.ne')
      (Nat.le_of_dvd pn hd),Eq.trans e.property.1 (Nat.mod_eq_of_lt hi),
      Eq.trans e.property.2 (Nat.mod_eq_of_lt hj)⟩
  · intro C
    obtain ⟨a,b,c,d⟩ := (both C).2.2.1
    unfold dmEulerChar
    omega
  · exact fun C => (both C).2.2.2
  · exact ⟨⟨5,1,1,1,2,by decide,by decide,by decide,by decide,by decide,by decide,by decide⟩,by decide⟩
  · exact ⟨⟨4,2,1,2,3,by decide,by decide,by decide,by decide,by decide,by decide,by decide⟩,by decide⟩
