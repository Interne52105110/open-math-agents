import OMAStatements.S_mo_317060
import Mathlib

/-!
Transform the trace matrix by congruence. Evaluate the index at unit vectors and their sum and difference.
-/

open OMA.S_mo_317060 in
theorem OMA.solution : type_of% @OMA.S_mo_317060.main := by
  have pos (x : ℤ) (hx : x ≠ 0) : 1 ≤ x*x := by
    have := mul_self_pos.mpr hx
    omega
  have coeff (a b c d p : ℤ) (h : ∀ x y, p ∣ cubicIndex a b c d x y) :
      p ∣ a ∧ p ∣ d ∧ p ∣ b+c ∧ p ∣ b-c := by
    have ha : p ∣ a := by simpa [cubicIndex] using h 1 0
    have hd : p ∣ d := by simpa [cubicIndex] using h 0 1
    refine ⟨ha,hd,?_,?_⟩
    · convert dvd_sub (dvd_sub (h 1 1) ha) hd using 1
      · rfl
      unfold cubicIndex
      ring
    · convert dvd_sub (dvd_add ha (dvd_neg.mpr hd)) (h 1 (-1)) using 1
      · rfl
      unfold cubicIndex
      ring
  have evenI (a b c d : ℤ) (ha : 2 ∣ a) (hd : 2 ∣ d) (hs : 2 ∣ b+c) (x y : ℤ) :
      2 ∣ cubicIndex a b c d x y := by
    have e : 2 ∣ x*y*(x-y) := by
      by_cases h : 2 ∣ x
      · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left h _) _
      by_cases l : 2 ∣ y
      · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right l _) _
      exact dvd_mul_of_dvd_right (by omega) _
    obtain ⟨u,hu⟩ := ha
    obtain ⟨v,hv⟩ := hd
    obtain ⟨w,hw⟩ := hs
    obtain ⟨z,hz⟩ := e
    refine ⟨u*x^3 + v*y^3 + w*x*y^2 + b*z,?_⟩
    unfold cubicIndex
    linear_combination x^3*hu + y^3*hv + x*y^2*hw + b*hz
  have four (z : ℤ) (he : 2 ∣ z) (hn : z ≠ 0) : 4 ≤ z*z := by
    obtain ⟨k,rfl⟩ := he
    nlinarith [pos k (by omega)]
  have sf (n : ℤ) (hp : n.natAbs.Prime) (m : ℤ) (h : m*m ∣ n) : m = 1 ∨ m = -1 := by
    have d := Int.natAbs_dvd_natAbs.mpr h
    rw [Int.natAbs_mul] at d
    rcases (Nat.dvd_prime hp).mp (dvd_trans (dvd_mul_right _ _) d) with e|e
    · omega
    · have hle := Nat.le_of_dvd hp.pos d
      have := hp.two_le
      nlinarith
  refine ⟨?_,?_,?_,?_,⟨by decide,sf _ (by change Nat.Prime 23; norm_num),?_,?_⟩,
    ⟨by decide,sf _ (by change Nat.Prime 503; norm_num),?_,?_⟩,?_⟩
  · intro t n
    refine ⟨?_,?_,pos,rfl⟩
    · unfold quadDisc det2 quadTr quadMul
      ring
    · intro u y
      simp only [quadElemDisc,quadDisc,det2,quadTr,quadMul]
      ring
  · intro n
    induction n with
    | zero => intro f _; rfl
    | succ n ih =>
      intro f h
      rw [sumFin,ih _ (fun i => h _),h,Nat.cast_succ]
  · intro a b c d
    refine ⟨?_,?_,?_,?_,?_,?_⟩
    · intro x y
      simp only [cubicMul,CubicElem.mk.injEq]
      exact ⟨by ring,by ring,by ring⟩
    · intro x y z
      simp only [cubicMul,CubicElem.mk.injEq]
      exact ⟨by ring,by ring,by ring⟩
    · rintro ⟨x,y,z⟩
      simp [cubicMul]
    · intro x y z
      simp only [cubicAdd,cubicMul,CubicElem.mk.injEq]
      exact ⟨by ring,by ring,by ring⟩
    · simp [cubicDisc,cubicTr,cubicMul,det3]
      ring
    · let B := fun x y => cubicTr a b c d (cubicMul a b c d x y)
      let E : Fin 3 → CubicElem := ![⟨1,0,0⟩,⟨0,1,0⟩,⟨0,0,1⟩]
      let G (v : Fin 3 → CubicElem) : Matrix (Fin 3) (Fin 3) ℤ :=
        Matrix.of (fun i j => B (v i) (v j))
      let col := fun x : CubicElem => ![x.c0,x.c1,x.c2]
      let M (v : Fin 3 → CubicElem) : Matrix (Fin 3) (Fin 3) ℤ :=
        Matrix.of (fun i j => col (v j) i)
      have gram (v : Fin 3 → CubicElem) : G v = (M v).transpose * G E * M v := by
        ext i j
        simp [G,M,E,col,B,Matrix.mul_apply,Fin.sum_univ_succ,cubicTr,cubicMul]
        ring
      have det (v : Fin 3 → CubicElem) : (G v).det =
          det3 (B (v 0) (v 0)) (B (v 0) (v 1)) (B (v 0) (v 2))
            (B (v 1) (v 0)) (B (v 1) (v 1)) (B (v 1) (v 2))
            (B (v 2) (v 0)) (B (v 2) (v 1)) (B (v 2) (v 2)) := by
        simp only [Matrix.det_fin_three,G,Matrix.of_apply,det3]
        ring
      intro u x y
      let z : CubicElem := ⟨u,x,y⟩
      let v : Fin 3 → CubicElem := ![⟨1,0,0⟩,z,cubicMul a b c d z z]
      have h : (M v).det = -cubicIndex a b c d x y := by
        simp [Matrix.det_fin_three,M,col,v,z,cubicMul,cubicIndex]
        ring
      calc
        _ = (G v).det := (det v).symm
        _ = _ := by
          rw [gram,Matrix.det_mul,Matrix.det_mul,Matrix.det_transpose,h,det E]
          change -cubicIndex a b c d x y * cubicDisc a b c d * -cubicIndex a b c d x y = _
          ring
  · intro a b c d
    refine ⟨⟨?_,?_⟩,?_,?_⟩
    · intro h
      obtain ⟨u,v,w,_⟩ := coeff a b c d 2 h
      exact ⟨u,v,w⟩
    · rintro ⟨u,v,w⟩
      exact evenI a b c d u v w
    · intro u v w x y
      exact four _ (evenI a b c d u v w x y)
    · intro p hp h
      obtain ⟨u,v,w,t⟩ := coeff a b c d p h
      refine ⟨u,hp b ?_,hp c ?_,v⟩
      · convert dvd_add w t using 1
        · rfl
        ring
      · convert dvd_sub w t using 1
        · rfl
        ring
  · exact fun _ _ h => pos _ h
  · exact ⟨1,0,by decide,by decide⟩
  · exact fun x y => four _ (evenI 2 1 (-1) 2 (by decide) (by decide) (by decide) x y)
  · exact ⟨1,0,by decide,by decide⟩
  · intro n
    induction n with
    | zero => intro f g _ _; simp [sumFin]
    | succ n ih =>
      intro f g u v
      have h := ih (fun i => f i.castSucc) (fun i => g i.castSucc)
        (fun i => u _) (fun i => v _)
      rw [sumFin,sumFin,Nat.cast_succ]
      split
      · next e => have := v _ e; omega
      · have := u ⟨n,Nat.lt_succ_self n⟩
        omega
