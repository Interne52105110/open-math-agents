import OMAStatements.S_mo_374992
import Mathlib

/-!
Index the average by nonzero residues. Multiplication permutes these indices.
A coordinate of the projection gives a quotient, and projecting a lift of
one gives the converse. Transport the eigenvector through the Artin map.
-/

open OMA.S_mo_374992 in
theorem OMA.solution : type_of% @OMA.S_mo_374992.main := by
  have allP (p n : ℕ) (hp : IsPrime (p+1)) (M : DeltaModule (p+1) n hp) (r : ℕ) :
      (∀ v, InEigenspace M r (charProj M r v) ∧ (InEigenspace M r v → charProj M r v = v)) ∧
      (HasNonzeroEigenspace M r ↔ HasDegreePQuotient M r) := by
    have pp : Nat.Prime (p+1) := Nat.prime_def.mpr hp
    let _ : Fact (Nat.Prime (p+1)) := ⟨pp⟩
    let _ : Field (Fin (p+1)) := inferInstanceAs (Field (ZMod (p+1)))
    have pos : 0 < p := by have := hp.1; omega
    let s := p - r % p
    have fermat (a : Fin (p+1)) (ha : a ≠ 0) : a^p = 1 := by
      have h := FiniteField.pow_card_sub_one_eq_one a ha
      simpa using h
    have wt (a : Fin (p+1)) (ha : a ≠ 0) : a^s * a^r = 1 := by
      have h : a^r = a^(r%p) := by
        conv_lhs => rw [← Nat.mod_add_div r p,pow_add,pow_mul,fermat a ha,one_pow,mul_one]
      rw [h,← pow_add,Nat.sub_add_cancel (Nat.mod_lt r pos).le,fermat a ha]
    have pow (a : ℕ) (ha : a < p+1) (k) :
        fpPow (p+1) hp.1 a k = (⟨a,ha⟩ : Fin (p+1))^k := by
      induction k with
      | zero => rw [pow_zero]; rfl
      | succ k ih => rw [pow_succ',← ih]; rfl
    let V := Fin n → Fin (p+1)
    let L (a : ℕ) (ha : 1 ≤ a) (hb : a < p+1) : V →ₗ[Fin (p+1)] V :=
      { toFun := M.act a ha hb
        map_add' := M.act_add a ha hb
        map_smul' := M.act_smul a ha hb }
    let U := {a : Fin (p+1) // a ≠ 0}
    let T (a : U) := L a.val.val (by
      have := a.property
      rw [Ne,Fin.ext_iff,Fin.val_zero] at this
      omega) a.val.isLt
    let u : Fin p → U := fun i => ⟨i.succ,Fin.succ_ne_zero i⟩
    have ub : Function.Bijective u := by
      constructor
      · intro i j h
        exact Fin.succ_injective _ (congrArg Subtype.val h)
      · rintro ⟨⟨_|i,hi⟩,h⟩
        · exact (h rfl).elim
        · exact ⟨⟨i,by omega⟩,rfl⟩
    let E := Equiv.ofBijective u ub
    let μ (a b : U) : U := ⟨a.val*b.val,mul_ne_zero a.property b.property⟩
    have mulT (a b : U) (v : V) : T (μ a b) v = T a (T b v) := by
      have nz (x : U) : 1 ≤ x.val.val := Nat.pos_of_ne_zero (fun e => x.property (Fin.ext e))
      exact M.act_mul _ _ (nz a) a.val.isLt (nz b) b.val.isLt (nz (μ a b)) (μ a b).val.isLt v
    have comm (a b : U) (v : V) : T a (T b v) = T b (T a v) := by
      rw [← mulT,← mulT,show μ a b = μ b a from Subtype.ext (mul_comm _ _)]
    let c : Fin (p+1) := ⟨p,by omega⟩
    have cn : c = (p : Fin (p+1)) := by
      exact (ZMod.natCast_zmod_val (show ZMod (p+1) from c)).symm
    have cc : c*c = 1 := by
      have h : c+1 = 0 := by
        rw [cn,← Nat.cast_succ]
        exact ZMod.natCast_self (p+1)
      linear_combination (c-1)*h
    let P : V →ₗ[Fin (p+1)] V := c • ∑ i : Fin p, (u i).val^s • T (u i)
    have form (v : V) : P v = c • ∑ i : Fin p, (u i).val^s • T (u i) v := by
      simp [P,LinearMap.sum_apply]
    have vs (f : ℕ → V) (k : ℕ) : vecSum (p+1) hp.1 k f = ∑ i : Fin k, f i.val := by
      induction k with
      | zero => simp only [Finset.univ_eq_empty,Finset.sum_empty]; rfl
      | succ k ih => rw [vecSum,ih,Fin.sum_univ_castSucc]; rfl
    have eq (v : V) : charProj M r v = P v := by
      dsimp only [charProj]
      rw [form,vs]
      apply congrArg (fun z : V => c • z)
      apply Finset.sum_congr rfl
      intro i _
      rw [dif_pos i.isLt,pow (i.val+1) i.succ.isLt]
      rfl
    have eig (v : V) : InEigenspace M r (P v) := by
      intro a ha hb
      let x : U := ⟨⟨a,hb⟩,fun h => by have : a = 0 := congrArg Fin.val h; omega⟩
      rw [pow a hb]
      change T x (P v) = x.val^r • P v
      rw [form,map_smul,map_sum,smul_comm (x.val^r) c]
      congr 1
      rw [Finset.smul_sum]
      let σ (i : Fin p) := E.symm (μ x (u i))
      have bij : Function.Bijective σ := by
        apply Finite.injective_iff_bijective.mp
        intro i j h
        have h1 := E.symm.injective h
        exact ub.1 (Subtype.ext (mul_left_cancel₀ x.property (congrArg Subtype.val h1)))
      apply Fintype.sum_bijective σ bij
      intro i
      have e : u (σ i) = μ x (u i) := E.apply_symm_apply _
      rw [e,map_smul,← mulT,smul_smul]
      have a1 : x.val^r * (μ x (u i)).val^s = (u i).val^s := by
        change x.val^r * (x.val * (u i).val)^s = _
        rw [mul_pow,← mul_assoc,mul_comm (x.val^r),wt _ x.property,one_mul]
      rw [a1]
    have fixP (v : V) (h : InEigenspace M r v) : P v = v := by
      have a (i : Fin p) : (u i).val^s • T (u i) v = v := by
        have e := h (i.val+1) (by omega) i.succ.isLt
        rw [pow (i.val+1) i.succ.isLt] at e
        change T (u i) v = (u i).val^r • v at e
        rw [e,smul_smul,wt _ (u i).property,one_smul]
      rw [form]
      simp_rw [a]
      rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,← Nat.cast_smul_eq_nsmul (Fin (p+1)),
        ← cn,smul_smul,cc,one_smul]
    refine ⟨fun v => by rw [eq]; exact ⟨eig v,fixP v⟩,?_,?_⟩
    · rintro ⟨v,hv,h⟩
      change v ≠ (0 : V) at hv
      obtain ⟨i,hi⟩ := Function.ne_iff.mp hv
      change v i ≠ 0 at hi
      refine ⟨fun w => P w i,?_,?_,?_,?_⟩
      · intro a b
        exact congrFun (map_add P a b) i
      · intro a b
        exact congrFun (map_smul P a b) i
      · intro y
        have b : Function.Bijective (fun z : Fin (p+1) => z * v i) :=
          Finite.injective_iff_bijective.mp (fun _ _ e => mul_right_cancel₀ hi e)
        obtain ⟨z,hz⟩ := b.2 y
        refine ⟨z • v,?_⟩
        change P (z • v) i = y
        rw [map_smul,fixP v h]
        exact hz
      · intro a ha hb w
        let x : U := ⟨⟨a,hb⟩,fun e => by have : a = 0 := congrArg Fin.val e; omega⟩
        have e : P (T x w) = T x (P w) := by
          rw [form,form,map_smul,map_sum]
          congr 1
          apply Finset.sum_congr rfl
          intro j _
          rw [map_smul,comm]
        exact congrFun (e.trans (eig w a ha hb)) i
    · rintro ⟨f,add,sm,sur,act⟩
      let F : V →ₗ[Fin (p+1)] Fin (p+1) := ⟨⟨f,add⟩,sm⟩
      obtain ⟨v,hv⟩ := sur 1
      have e : F (P v) = 1 := by
        have a (i : Fin p) : F ((u i).val^s • T (u i) v) = 1 := by
          have b := act (i.val+1) (by omega) i.succ.isLt v
          rw [pow (i.val+1) i.succ.isLt,hv] at b
          change F (T (u i) v) = (u i).val^r * 1 at b
          rw [map_smul,b,mul_one,smul_eq_mul,wt _ (u i).property]
        rw [form,map_smul,map_sum]
        simp_rw [a]
        rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one,← cn,
          smul_eq_mul,cc]
      refine ⟨P v,fun h => ?_,eig v⟩
      change P v = 0 at h
      rw [h,map_zero] at e
      exact zero_ne_one e
  constructor
  · rintro (_|p) n hp M r
    · have := hp.1; omega
    exact (allP p n hp M r).1
  · rintro (_|p) m n hp A G r t
    · have := hp.1; omega
    rw [← (allP p n hp G r).2]
    have z : t.toFun (vecZero m (p+1) hp.1) = vecZero n (p+1) hp.1 := by
      have zero (k) (v : Fin k → Fin (p+1)) :
          vecSmul (p+1) hp.1 ⟨0,by omega⟩ v = vecZero k (p+1) hp.1 := by
        funext i
        apply Fin.ext
        simp [vecSmul,fpMul,vecZero]
      have h := t.map_smul ⟨0,by omega⟩ (vecZero m _ hp.1)
      rw [zero,zero] at h
      exact h
    have inj := Function.LeftInverse.injective t.left_inv
    constructor
    · rintro ⟨v,h,e⟩
      refine ⟨t.toFun v,fun a => h (inj (a.trans z.symm)),?_⟩
      intro a b c
      rw [← t.map_act,e a b c,t.map_smul]
    · rintro ⟨w,h,e⟩
      refine ⟨t.invFun w,fun a => h ?_,?_⟩
      · exact (t.right_inv w).symm.trans ((congrArg t.toFun a).trans z)
      intro a b c
      apply inj
      rw [t.map_act,t.map_smul,t.right_inv,e a b c]
