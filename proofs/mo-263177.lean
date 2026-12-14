import OMAStatements.S_mo_263177
import Mathlib

/-!
Use exactness to identify injectivity of each restriction with surjectivity of the
preceding connecting map. In the example multiply the first free coordinate by four
and take the direct sum of its cokernel with a copy of the residues modulo two.
-/

open OMA.S_mo_263177 in
theorem OMA.solution : type_of% @OMA.S_mo_263177.main := by
  have cancel {R : CommRingObj} (M : ModObj R) (x y : M.carrier)
      (h : M.add (M.neg x) y = M.zero) : x = y := by
    have e := congrArg (M.add x) h
    rw [← M.add_assoc, M.add_comm x (M.neg x), M.add_left_neg, M.zero_add,
      M.add_comm, M.zero_add] at e
    exact e.symm
  have mz {R : CommRingObj} {A B : ModObj R} (f : ModHom A B) :
      f.toFun A.zero = B.zero := by
    have h := f.map_add A.zero A.zero
    rw [A.zero_add] at h
    have e := congrArg (B.add (B.neg (f.toFun A.zero))) h
    rw [← B.add_assoc,B.add_left_neg,B.zero_add] at e
    exact e.symm
  have inj {R : CommRingObj} {A B : ModObj R} (f : ModHom A B)
      (h : ∀ x, f.toFun x = B.zero → x = A.zero) : IsInj f := by
    intro x y he
    apply cancel
    apply h
    rw [f.map_add,← he,← f.map_add,A.add_left_neg,mz]
  have sq {R : CommRingObj} (F : OrbitFiltration R) (i q x) :
      (abDiff F (i+1) (q+1)).toFun ((abDiff F i q).toFun x) = (F.H_rel (i+2) (q+2)).zero := by
    simp only [abDiff,(F.exact_rel (i+1) (q+1)).1,mz]
  have equiv (R : CommRingObj) (F : OrbitFiltration R) (k : ℕ) :
      (∀ j q, j ≤ k+1 → IsInj (F.γ j (q+j))) ↔
      (∀ q, IsInj (F.γ 0 q) ∧ IsExact (F.γ 0 q) (abDiff F 0 q) ∧
        ∀ i, i < k → IsExact (abDiff F i (q+i)) (abDiff F (i+1) (q+i+1))) := by
    have sur (i q) (h : IsInj (F.γ i (q+1))) : IsSurj (F.δ i q) := by
      intro x
      apply (F.exact_conn i q).2
      exact h _ _ (((F.exact_pair i (q+1)).1 x).trans (mz _).symm)
    constructor
    · intro h q
      have lift (i) (hi : i ≤ k) (y) (hy : (abDiff F i (q+i)).toFun y =
          (F.H_rel (i+1) (q+i+1)).zero) :
          ∃ x, (F.γ i (q+i)).toFun x = y := by
        apply (F.exact_rel i (q+i)).2
        exact h (i+1) q (by omega) _ _ (hy.trans (mz _).symm)
      refine ⟨h 0 q (by omega), ⟨?_,lift 0 (Nat.zero_le _)⟩, ?_⟩
      · intro x
        simp only [abDiff,(F.exact_rel 0 q).1,mz]
      · intro i hi
        refine ⟨sq F i (q+i), ?_⟩
        intro y hy
        obtain ⟨x,hx⟩ := lift (i+1) hi y hy
        obtain ⟨z,hz⟩ := sur i (q+i) (by
          rw [show q+i+1 = q+1+i by omega]
          exact h i (q+1) (by omega)) x
        exact ⟨z, (congrArg (F.γ (i+1) (q+i+1)).toFun hz).trans hx⟩
    · intro h j
      induction j with
      | zero => exact fun q _ => (h q).1
      | succ i ih =>
        intro q hi
        apply inj
        intro x hx
        obtain ⟨y,hy⟩ := sur i (q+i) (by
          rw [show q+i+1 = q+1+i by omega]
          exact ih (q+1) (by omega)) x
        have z : (abDiff F i (q+i)).toFun y = (F.H_rel (i+1) (q+i+1)).zero :=
          (congrArg (F.γ (i+1) (q+i+1)).toFun hy).trans hx
        rw [← hy]
        cases i with
        | zero =>
          obtain ⟨t,ht⟩ := (h q).2.1.2 y z
          rw [← ht]
          exact (F.exact_rel 0 q).1 t
        | succ i =>
          obtain ⟨t,ht⟩ := ((h q).2.2 i (by omega)).2 y z
          rw [← ht]
          exact (F.exact_rel (i+1) (q+i+1)).1 _
  refine ⟨?_,equiv,?_⟩
  · intro R C F
    have ker (i q) (S : MultSet R) (h : IsSTorsion S (F.H_pair (i+1) q))
        (x) (hx : (F.γ i q).toFun x = (F.H_rel i q).zero) :
        ∃ s, S.mem s ∧ (F.H_pair i q).smul s x = (F.H_pair i q).zero := by
      obtain ⟨y,rfl⟩ := (F.exact_pair i q).2 x hx
      obtain ⟨s,a,b⟩ := h y
      exact ⟨s,a,by rw [← (F.β i q).map_smul,b,mz]⟩
    refine ⟨fun k M h S a => h S (C.mono k S a),sq F,?_,?_,?_⟩
    · intro i q a b S h
      refine ⟨ker i q S (a S h),?_⟩
      intro y
      obtain ⟨s,u,v⟩ := b S h ((F.δ i q).toFun y)
      refine ⟨s,u,(F.exact_rel i q).2 _ ?_⟩
      rw [(F.δ i q).map_smul,v]
    · intro i q a S h y hy
      obtain ⟨s,u,v⟩ := ker (i+1) (q+1) S (a S h) ((F.δ i q).toFun y) hy
      refine ⟨s,u,(F.exact_rel i q).2 _ ?_⟩
      rw [(F.δ i q).map_smul,v]
    · intro k a b
      apply (equiv R F k).mp
      intro i q hi
      apply inj
      intro x hx
      obtain ⟨t,rfl⟩ := (F.exact_pair i (q+i)).2 x hx
      exact b i q hi _ (F.β i (q+i)) (a i q hi) t
  · intro K
    let R : CommRingObj := ⟨ℤ,0,1,(· + ·),Neg.neg,(· * ·),add_assoc,add_comm,zero_add,
      neg_add_cancel,mul_assoc,mul_comm,one_mul,mul_add⟩
    let M (A : Type) [AddCommGroup A] : ModObj R :=
      ⟨A,0,(· + ·),Neg.neg,fun (r : ℤ) x => r • x,add_assoc,add_comm,zero_add,neg_add_cancel,
        one_smul ℤ, fun (r s : ℤ) x => mul_smul r s x, fun (r : ℤ) x y => smul_add r x y,
        fun (r s : ℤ) x => add_smul r s x⟩
    let V := ℤ × ℤ × ℤ × ℤ
    let W := ZMod 4 × ZMod 2
    let e : ModHom (freeMod4 R) (M V) := ⟨id,fun _ _ => rfl,by
      change ∀ (x : ℤ) (y : ℤ × ℤ × ℤ × ℤ),
        (x*y.1,x*y.2.1,x*y.2.2.1,x*y.2.2.2) = x • y
      rintro x ⟨a,b,c,d⟩
      simp [Prod.smul_mk]⟩
    let u : ModHom (M V) (freeMod4 R) :=
      ⟨id,fun _ _ => rfl,fun x y => (e.map_smul x y).symm⟩
    let f : ModHom (M V) (M V) :=
      ⟨fun x : V => (4*x.1,x.2),by
        intro x y
        change (4*(x.1+y.1),x.2+y.2) = (4*x.1+4*y.1,x.2+y.2)
        rw [mul_add],by
        intro r x
        change ℤ at r
        change ℤ × ℤ × ℤ × ℤ at x
        change (4*((r : ℤ) • x.1), (r : ℤ) • x.2) = (r • (4*x.1),r • x.2)
        exact Prod.ext (mul_left_comm (4 : ℤ) r x.1) rfl⟩
    let a : ModHom (M V) (M W) :=
      ⟨fun x : V => ((x.1 : ZMod 4),0),by
        intro x y
        change (((x.1+y.1 : ℤ) : ZMod 4), (0 : ZMod 2)) =
          ((x.1 : ZMod 4) + (y.1 : ZMod 4),0+0)
        simp,by
        intro r x
        change ℤ at r
        change ℤ × ℤ × ℤ × ℤ at x
        change ((((r : ℤ) • x.1 : ℤ) : ZMod 4), (0 : ZMod 2)) =
          ((r : ℤ) • (x.1 : ZMod 4),(r : ℤ) • 0)
        simp [zsmul_eq_mul]⟩
    let b : ModHom (M W) (M (ZMod 2)) := ⟨Prod.snd,fun _ _ => rfl,fun _ _ => rfl⟩
    have reg (x : V) (h : (2 : ℤ) • x = 0) : x = 0 := by
      rcases x with ⟨x,y,z,t⟩
      simp [V,Prod.smul_mk,Prod.mk_eq_zero] at h ⊢
      exact h
    have nz : ∃ y, (M W).smul (2 : ℤ) y ≠ (M W).zero := by
      refine ⟨((1 : ZMod 4),(0 : ZMod 2)),?_⟩
      change (2 : ℤ) • ((1 : ZMod 4),(0 : ZMod 2)) ≠ 0
      decide
    have kill (y : ZMod 2) : (2 : ℤ) • y = 0 := by
      rw [zsmul_eq_mul,show ((2 : ℤ) : ZMod 2) = 0 by decide,zero_mul]
    refine ⟨R,(2 : ℤ),(2 : ℤ),M V,M V,M W,M (ZMod 2),e,u,f,a,b,
      fun _ => rfl,fun _ => rfl,?_,⟨?_,?_⟩,⟨fun _ => rfl,?_⟩,
      fun y => ⟨((0 : ZMod 4),y),rfl⟩,reg,reg,?_,nz,nz,⟨(1 : ZMod 2),one_ne_zero⟩,kill,kill⟩
    · intro x y h
      change (4*x.1,x.2) = (4*y.1,y.2) at h
      obtain ⟨h₁,h₂⟩ := Prod.mk.inj h
      exact Prod.ext (mul_left_cancel₀ (by decide : (4 : ℤ) ≠ 0) h₁) h₂
    · intro x
      change (((4*x.1 : ℤ) : ZMod 4),(0 : ZMod 2)) = (0,0)
      refine Prod.ext ?_ rfl
      exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ 4).mpr ⟨x.1,rfl⟩
    · intro x h
      have z : (x.1 : ZMod 4) = 0 := congrArg (fun w : W => w.1) h
      obtain ⟨y,hy⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 4).mp z
      exact ⟨(y,x.2),Prod.ext hy.symm rfl⟩
    · intro x h
      exact ⟨((x.1.val : ℤ),(0 : ℤ),(0 : ℤ),(0 : ℤ)),Prod.ext
        (by change ((x.1.val : ℤ) : ZMod 4) = x.1; rw [Int.cast_natCast,ZMod.natCast_zmod_val])
        h.symm⟩
    · intro y
      change W at y
      change (4 : ℤ) • y = 0
      apply Prod.ext
      · change (4 : ℤ) • (y.1 : ZMod 4) = 0
        rw [zsmul_eq_mul,show ((4 : ℤ) : ZMod 4) = 0 by decide,zero_mul]
      · change (4 : ℤ) • (y.2 : ZMod 2) = 0
        rw [zsmul_eq_mul,show ((4 : ℤ) : ZMod 2) = 0 by decide,zero_mul]
