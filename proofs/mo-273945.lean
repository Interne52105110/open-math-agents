import OMAStatements.S_mo_273945
import Mathlib

/-!
Transfer the periodic character to the prime field and use the Gauss sum
product formula. Apply the first coefficient after Fricke to the Hecke
identity, factoring each nonzero summand using a modular inverse. The
Fricke square and conjugation identities give the remaining norm.
-/

open OMA.S_mo_273945 in
theorem OMA.solution : type_of% @OMA.S_mo_273945.main := by
  intro C V _ _ J p k χ z w a l sm sl r co f hp hc hz hx hn
  obtain ⟨hne,hd,ja,jm,j1,jj⟩ := hc
  obtain ⟨hp,hdiv⟩ := hp
  let _ : Fact p.Prime := ⟨Nat.prime_def.mpr ⟨hp,hdiv⟩⟩
  let _ : Nontrivial C := ⟨1,0,hne⟩
  let _ : NoZeroDivisors C := ⟨fun {x y} => hd x y⟩
  let _ : IsDomain C := NoZeroDivisors.to_isDomain _
  let j : C →+* C := { toFun := J, map_one' := j1, map_mul' := jm,
                       map_add' := ja, map_zero' := by simpa using ja 0 0 }
  obtain ⟨per,x0,x1,xm,xj,b,hb,hbp,hb'⟩ := hx
  have periodic (n : ℕ) : χ (n%p) = χ n := by
    have h (t : ℕ) : χ (n%p + p*t) = χ (n%p) := by
      induction t with
      | zero => simp
      | succ t ih => rw [Nat.mul_succ,← Nat.add_assoc,per,ih]
    exact (by rw [← h (n/p), Nat.mod_add_div])
  let X : MulChar (ZMod p) C := {
    toFun := fun x => χ x.val
    map_one' := by rw [ZMod.val_one_eq_one_mod,periodic,x1]
    map_mul' := by intro x y; rw [ZMod.val_mul,periodic,xm]
    map_nonunit' := by
      intro x h
      rw [isUnit_iff_ne_zero,not_not] at h
      rw [h,ZMod.val_zero,x0] }
  have xt (x : ZMod p) : X x = χ x.val := rfl
  have nt : X ≠ 1 := by
    intro h
    have nz : (b : ZMod p) ≠ 0 := by
      intro e
      have hh := ZMod.val_natCast_of_lt hbp
      rw [e,ZMod.val_zero] at hh
      omega
    apply hb'
    rw [← ZMod.val_natCast_of_lt hbp,← xt,h,MulChar.one_apply (isUnit_iff_ne_zero.mpr nz)]
  let Y := AddChar.zmodChar p hz.1
  have yt (x : ZMod p) : Y x = z ^ x.val := rfl
  have yp : Y.IsPrimitive := by
    apply AddChar.IsPrimitive.of_ne_one
    intro e
    apply hz.2.2 1 le_rfl hp
    rw [← AddChar.zmodChar_apply' hz.1 1]
    change Y _ = _
    rw [e]
    rfl
  have xi (x : ZMod p) : X⁻¹ x = j (X x) := by
    rw [MulChar.inv_apply']
    by_cases h : x = 0
    · rw [h,inv_zero,xt,ZMod.val_zero,x0,map_zero]
    have hi : X x * X x⁻¹ = 1 := by rw [← map_mul,mul_inv_cancel₀ h,map_one]
    have hv : 1 ≤ x.val := Nat.pos_of_ne_zero (fun e => h ((ZMod.val_eq_zero x).mp e))
    exact mul_left_cancel₀ (left_ne_zero_of_mul_eq_one hi) (hi.trans (xj _ hv (ZMod.val_lt x)).symm)
  have yi (x : ZMod p) : Y⁻¹ x = j (Y x) := by
    have hi : Y x * Y (-x) = 1 := by rw [← Y.map_add_eq_mul,add_neg_cancel,Y.map_zero_eq_one]
    apply mul_left_cancel₀ (left_ne_zero_of_mul_eq_one hi)
    rw [AddChar.inv_apply,hi,yt,map_pow,← mul_pow,show z * j z = 1 from hz.2.1,one_pow]
  have neg : X (-1) = χ (p-1) := by
    have aux (n : ℕ) (hn : 2 ≤ n) : (-1 : ZMod n).val = n-1 := by
      cases n with
      | zero => omega
      | succ m => exact ZMod.val_neg_one m
    rw [xt,aux p hp]
  have sq : χ (p-1) * χ (p-1) = 1 := by rw [← neg,← map_mul,neg_mul_neg,one_mul,map_one]
  have jneg : J (χ (p-1)) = χ (p-1) := by
    change j _ = _
    rw [← neg,← xi,MulChar.inv_apply',inv_neg,inv_one]
  have reindex (F : ℕ → C) : (∑ i ∈ Finset.range p, F i) = ∑ x : ZMod p, F x.val := by
    refine Finset.sum_bij (fun i _ => (i : ZMod p)) (fun _ _ => Finset.mem_univ _) ?_ ?_ ?_
    · intro i hi k hk h
      simpa only [ZMod.val_natCast_of_lt (Finset.mem_range.mp hi),
        ZMod.val_natCast_of_lt (Finset.mem_range.mp hk)] using congrArg ZMod.val h
    · exact fun x _ => ⟨x.val,Finset.mem_range.mpr (ZMod.val_lt x),ZMod.natCast_zmod_val x⟩
    · intro i hi
      rw [ZMod.val_natCast_of_lt (Finset.mem_range.mp hi)]
  have sum (F : ℕ → C) (n : ℕ) : sumRange n F = ∑ i ∈ Finset.range n, F i := by
    induction n with
    | zero => simp [sumRange]
    | succ n ih => rw [sumRange,ih,Finset.sum_range_succ]
  have g : OMA.S_mo_273945.gaussSum p χ z = _root_.gaussSum X Y := by
    unfold OMA.S_mo_273945.gaussSum
    rw [sum,reindex]
    rfl
  have gc : J (OMA.S_mo_273945.gaussSum p χ z) = _root_.gaussSum X⁻¹ Y⁻¹ := by
    rw [g]
    change j _ = _
    simp only [_root_.gaussSum,map_sum,map_mul,xi,yi]
  have gg : OMA.S_mo_273945.gaussSum p χ z * J (OMA.S_mo_273945.gaussSum p χ z) = p := by
    rw [gc,g,gaussSum_mul_gaussSum_eq_card nt yp,ZMod.card]
  have gi : OMA.S_mo_273945.gaussSum p (fun n => J (χ n)) z = _root_.gaussSum X⁻¹ Y := by
    unfold OMA.S_mo_273945.gaussSum
    rw [sum,reindex]
    simp only [_root_.gaussSum,xi]
    rfl
  obtain ⟨_,wt,jw,_,sa,ss,sc,sw,rs,rr,rw',ca,cs,level,cf,cr,hecke,fr,c0,cu⟩ := hn
  have ll : l * J l = 1 := by
    have h := congrArg co (rw' f)
    rw [fr,rs,rr,cs,cf,mul_one,cs] at h
    have e := congrArg co (sc f (frickeMat p) (frickeMat p))
    rw [sw,fr,ss,cs,cs,cf,mul_one] at e
    rw [h,mul_left_comm,e,sq]
  refine ⟨gg,?_,ll,?_⟩
  · rw [gi,← mul_gaussSum_inv_eq_gaussSum X⁻¹ Y,MulChar.inv_apply',inv_neg,inv_one,
      neg,← gc,mul_left_comm,gg]
  let W := frickeMat p
  let L : V →+ C := AddMonoidHom.mk' (fun v => co (sl v W)) (by
    intro x y
    rw [sa,ca])
  have ls (c : C) (v : V) : L (sm c v) = c * L v := by
    change co (sl (sm c v) W) = _
    rw [ss,cs]
    rfl
  let U := fun n : ℕ => sl f (1,(n:ℤ),0,(p:ℤ))
  have term (x : ZMod p) : L (U x.val) = X x⁻¹ * Y⁻¹ x⁻¹ := by
    change co (sl (sl f (1,(x.val:ℤ),0,(p:ℤ))) (frickeMat p)) = _
    rw [sc]
    by_cases h : x = 0
    · rw [sc] at c0
      simp only [h,ZMod.val_zero,Nat.cast_zero,inv_zero,xt,x0,zero_mul]
      simpa [matMul,frickeMat] using c0
    have dv : (p : ℤ) ∣ (x.val:ℤ) * ((x⁻¹).val:ℤ) - 1 := by
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
      simp [mul_inv_cancel₀ h]
    obtain ⟨q,hq⟩ := dv
    have det : (x.val:ℤ) * ((x⁻¹).val:ℤ) - q*p = 1 := by linear_combination hq
    have factor :
        matMul (1,(x.val:ℤ),0,(p:ℤ)) (frickeMat p) =
          matMul ((x.val:ℤ),q,(p:ℤ),((x⁻¹).val:ℤ)) ((p:ℤ),-((x⁻¹).val:ℤ),0,(p:ℤ)) := by
      simp only [matMul,frickeMat,Prod.mk.injEq]
      exact ⟨by ring,by linear_combination hq,by ring,by ring⟩
    have rem : (((x⁻¹).val:ℤ) % (p:ℤ)).toNat = (x⁻¹).val := by
      rw [Int.emod_eq_of_lt (by positivity) (by exact_mod_cast ZMod.val_lt x⁻¹),Int.toNat_natCast]
    let _ : NeZero x⁻¹ := ⟨inv_ne_zero h⟩
    rw [factor,← sc,level _ _ _ _ det (dvd_refl _),ss,cs,cu,rem,cf,mul_one,
      xt,AddChar.inv_apply,yt,ZMod.val_neg_of_ne_zero]
    rw [Nat.mod_eq_of_lt (by have := (ZMod.val_eq_zero x⁻¹).not.mpr (inv_ne_zero h); omega)]
  have sumV (n : ℕ) : L (sumRangeV n U) = ∑ i ∈ Finset.range n, L (U i) := by
    induction n with
    | zero => simp [sumRangeV]
    | succ n ih => rw [sumRangeV,map_add,ih,Finset.sum_range_succ]
  have phase : a*l = w * χ (p-1) * OMA.S_mo_273945.gaussSum p χ z := by
    have h := congrArg L hecke
    rw [ls,ls,show L f = l by change co (sl f (frickeMat p)) = l; rw [fr,cs,cr,mul_one]] at h
    change w * L (sumRangeV p U) = a*l at h
    rw [← h,sumV,reindex (fun n => L (U n))]
    have eq : (∑ x : ZMod p, L (U x.val)) = _root_.gaussSum X Y⁻¹ := by
      simp only [term]
      exact Equiv.sum_comp (Equiv.inv (ZMod p)) (fun x => X x * Y⁻¹ x)
    rw [eq,g,← neg,← mul_gaussSum_inv_eq_gaussSum X Y,mul_assoc,← mul_assoc (X (-1)),
      neg,sq,one_mul]
  have ap : a = w * χ (p-1) * J l * OMA.S_mo_273945.gaussSum p χ z := by
    calc
      a = a*l*J l := by rw [mul_assoc,ll,mul_one]
      _ = _ := by rw [phase]; ring
  refine ⟨phase,ap,?_⟩
  rw [ap,jm,jm,jm,jw,jneg,jj]
  calc
    _ = w*w * (χ (p-1)*χ (p-1)) * (l*J l) * (OMA.S_mo_273945.gaussSum p χ z * J (OMA.S_mo_273945.gaussSum p χ z)) := by ring
    _ = _ := by rw [sq,ll,gg,mul_one,mul_one,wt]
