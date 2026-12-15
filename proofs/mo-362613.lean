import OMAStatements.S_mo_362613
import Mathlib

/-!
Use explicit eigenvectors when the trace is nonzero. At trace zero the matrix squares
to zero, so diagonalizability or finite order of its unipotent translate forces vanishing.
-/

open OMA.S_mo_362613 in
theorem OMA.solution : type_of% @OMA.S_mo_362613.main := by
  have assoc (A B C : Mat2) : (A.mul B).mul C = A.mul (B.mul C) := by
    simp only [Mat2.mul, Mat2.mk.injEq]
    exact ⟨by ring, by ring, by ring, by ring⟩
  have left (A : Mat2) : Mat2.id.mul A = A := by simp [Mat2.mul,Mat2.id]
  have right (A : Mat2) : A.mul Mat2.id = A := by simp [Mat2.mul,Mat2.id]
  have zero : IsHodgeTate Mat2.zero := ⟨Mat2.id,Mat2.id,0,0,left _,left _,by
    rw [left,right]; simp [Mat2.diag,Mat2.zero]⟩
  have sq (A : Mat2) (h : HasHodgeTateSenWeights A 1) : A.mul A = Mat2.zero := by
    obtain ⟨ht,hd⟩ := h
    norm_num [Mat2.trace] at ht
    unfold Mat2.det at hd
    simp only [Mat2.mul,Mat2.zero,Mat2.mk.injEq]
    exact ⟨by linear_combination A.a * ht - hd, by linear_combination A.b * ht,
      by linear_combination A.c * ht, by linear_combination A.d * ht - hd⟩
  have iffZ (A : Mat2) (h : HasHodgeTateSenWeights A 1) :
      IsHodgeTate A ↔ A = Mat2.zero := by
    refine ⟨?_,fun e => e.symm ▸ zero⟩
    rintro ⟨P,Q,u,v,hp,_,he⟩
    have e : (Mat2.diag u v).mul (Mat2.diag u v) = Mat2.zero := by
      rw [← he,assoc,← assoc P (Q.mul A),← assoc P Q,hp,left,assoc Q A,← assoc A A,sq A h]
      simp [Mat2.mul,Mat2.zero]
    have eu := congrArg Mat2.a e
    have ev := congrArg Mat2.d e
    simp [Mat2.diag,Mat2.mul,Mat2.zero] at eu ev
    have eh := congrArg (fun M => (P.mul M).mul Q) he
    rw [← assoc P,← assoc P,hp,left,assoc,hp,right] at eh
    simpa [Mat2.mul,Mat2.diag,eu,ev,Mat2.zero] using eh
  refine ⟨?_,?_,iffZ,?_⟩
  · rintro k ⟨a,b,c,d⟩ hk ⟨ht,hd⟩
    simp only [Mat2.trace,Mat2.det] at ht hd
    have hn : a+d ≠ 0 := by rw [ht]; exact sub_ne_zero.mpr (by exact_mod_cast hk.ne')
    let w : ℤ := k - (1:ℤ)
    have hw : (w:ℚ) = a+d := by simp [w,ht]
    have diag (P Q : Mat2) (p : P.mul Q = Mat2.id) (q : Q.mul P = Mat2.id)
        (e : Mat2.mul ⟨a,b,c,d⟩ P = P.mul (Mat2.diag w 0)) :
        IsHodgeTate ⟨a,b,c,d⟩ :=
      ⟨P,Q,w,0,p,q,by rw [assoc,e,← assoc,q,left,Int.cast_zero]⟩
    by_cases hb : b = 0
    · by_cases hc : c = 0
      · subst b c
        rcases mul_eq_zero.mp (by simpa using hd : a*d = 0) with h|h
        · exact ⟨Mat2.id,Mat2.id,0,w,left _,left _,by
            rw [left,right]; simp [Mat2.diag,hw,h]⟩
        · exact ⟨Mat2.id,Mat2.id,w,0,left _,left _,by
            rw [left,right]; simp [Mat2.diag,hw,h]⟩
      · apply diag ⟨a,-d,c,c⟩ ⟨c/(c*(a+d)),d/(c*(a+d)),-c/(c*(a+d)),a/(c*(a+d))⟩
        · simp only [Mat2.mul,Mat2.id,Mat2.mk.injEq]
          refine ⟨?_,?_,?_,?_⟩ <;> field_simp <;> ring
        · simp only [Mat2.mul,Mat2.id,Mat2.mk.injEq]
          refine ⟨?_,?_,?_,?_⟩ <;> field_simp <;> ring
        · simp only [Mat2.mul,Mat2.diag,Mat2.mk.injEq,hw]
          exact ⟨by linear_combination -hd,by linear_combination -hd,by ring,by ring⟩
    · apply diag ⟨b,b,d,-a⟩ ⟨a/(b*(a+d)),b/(b*(a+d)),d/(b*(a+d)),-b/(b*(a+d))⟩
      · simp only [Mat2.mul,Mat2.id,Mat2.mk.injEq]
        refine ⟨?_,?_,?_,?_⟩ <;> field_simp <;> ring
      · simp only [Mat2.mul,Mat2.id,Mat2.mk.injEq]
        refine ⟨?_,?_,?_,?_⟩ <;> field_simp <;> ring
      · simp only [Mat2.mul,Mat2.diag,Mat2.mk.injEq,hw]
        exact ⟨by ring,by ring,by linear_combination -hd,by linear_combination -hd⟩
  · rintro A h ⟨m,hm,he⟩
    apply (iffZ A h).mpr
    have hs := sq A h
    simp only [Mat2.mul,Mat2.zero,Mat2.mk.injEq] at hs
    have pow (n : ℕ) : (Mat2.id.add A).pow n =
        ⟨1+n*A.a,n*A.b,n*A.c,1+n*A.d⟩ := by
      induction n with
      | zero => simp [Mat2.pow,Mat2.id]
      | succ n ih =>
        rw [Mat2.pow,ih]
        simp only [Mat2.mul,Mat2.id,Mat2.add,Mat2.mk.injEq,Nat.cast_succ]
        exact ⟨by linear_combination (n:ℚ)*hs.1,by linear_combination (n:ℚ)*hs.2.1,
          by linear_combination (n:ℚ)*hs.2.2.1,by linear_combination (n:ℚ)*hs.2.2.2⟩
    rw [pow] at he
    simp [Mat2.id,hm.ne'] at he
    cases A
    simp [Mat2.zero] at he ⊢
    exact he
  · intro h
    have hw : HasHodgeTateSenWeights ⟨0,1,0,0⟩ 1 := by
      norm_num [HasHodgeTateSenWeights,Mat2.trace,Mat2.det]
    have he := (iffZ _ hw).mp (h _ hw ⟨rfl,rfl,rfl⟩)
    exact one_ne_zero (show (1:ℚ) = 0 from congrArg Mat2.b he)
