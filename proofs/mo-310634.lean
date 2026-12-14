import OMAStatements.S_mo_310634
import Mathlib

/-!
Lift torsion by correcting a lift in the divisible kernel. Use residues for the diagonal
presentation and compute the Kummer identities in the prime field.
-/

open OMA.S_mo_310634 in
theorem OMA.solution : type_of% @OMA.S_mo_310634.main := by
  have mz {A B : AbGroup} (f : AbHom A B) : f.toFun A.zero = B.zero := by
    have e := f.map_add A.zero A.zero
    rw [A.zero_add] at e
    have t := congrArg (B.add (B.neg (f.toFun A.zero))) e
    rw [← B.add_assoc, B.add_left_neg, B.zero_add] at t
    exact t.symm
  have mn {A B : AbGroup} (f : AbHom A B) (n) (x) :
      f.toFun (nsmul A n x) = nsmul B n (f.toFun x) := by
    induction n with
    | zero => exact mz f
    | succ n ih => rw [nsmul, f.map_add, ih, nsmul]
  have na (A : AbGroup) (n) (x y) :
      nsmul A n (A.add x y) = A.add (nsmul A n x) (nsmul A n y) := by
    induction n with
    | zero => exact (A.zero_add _).symm
    | succ n ih =>
      simp only [nsmul, ih, A.add_assoc]
      rw [← A.add_assoc (nsmul A n y), A.add_comm (nsmul A n y) x, A.add_assoc]
  have seslem (A B C : AbGroup) (s : ShortExactSeq A B C) (n) (hd : IsNDivisible A n) :
      (∀ x, IsNTorsion B n x → s.surj.toFun x = C.zero →
        ∃ a, IsNTorsion A n a ∧ s.inj.toFun a = x) ∧
      (∀ y, IsNTorsion C n y → ∃ x, IsNTorsion B n x ∧ s.surj.toFun x = y) ∧
      (HasNoNTorsion B n → HasNoNTorsion C n) := by
    have lift (y) (hy : IsNTorsion C n y) : ∃ x, IsNTorsion B n x ∧ s.surj.toFun x = y := by
      obtain ⟨x,hx⟩ := s.surj_surjective y
      obtain ⟨a,ha⟩ := (s.exact_im_eq_ker (nsmul B n x)).mp (by rw [mn,hx]; exact hy)
      obtain ⟨b,hb⟩ := hd (A.neg a)
      refine ⟨B.add (s.inj.toFun b) x, ?_, ?_⟩
      · unfold IsNTorsion
        rw [na, ← mn, hb, ← ha, ← s.inj.map_add, A.add_left_neg, mz]
      · rw [s.surj.map_add, (s.exact_im_eq_ker _).mpr ⟨b,rfl⟩, C.zero_add, hx]
    refine ⟨?_, lift, ?_⟩
    · intro x hx h
      obtain ⟨a,ha⟩ := (s.exact_im_eq_ker x).mp h
      refine ⟨a, s.inj_injective _ _ ?_, ha⟩
      rw [mn,ha,mz]
      exact hx
    · intro h y hy
      obtain ⟨x,hx,e⟩ := lift y hy
      rw [← e, h x hx, mz]
  have zm (n) (hn : 1 ≤ n) (x : Fin n) (k) :
      (show Fin n from nsmul (zmodAbGroup n hn) k x).val = (k*x.val)%n := by
    induction k with
    | zero => simp [nsmul,zmodAbGroup]
    | succ k ih =>
      change ((show Fin n from nsmul (zmodAbGroup n hn) k x).val + x.val) % n = _
      rw [ih, Nat.mod_add_mod, Nat.succ_mul]
  have zeroHom (G : AbGroup) (n) (hn : 1 ≤ n) (hd : IsNDivisible G n)
      (f : AbHom G (zmodAbGroup n hn)) (x) : f.toFun x = (zmodAbGroup n hn).zero := by
    obtain ⟨y,rfl⟩ := hd x
    rw [mn]
    apply Fin.ext
    exact (zm n hn (f.toFun y) n).trans (Nat.mul_mod_right _ _)
  have mpow (p t n : ℕ) : modPow p t n = (t ^ n) % p := by
    induction n with
    | zero => rw [modPow,pow_zero]
    | succ n ih => rw [modPow,ih,Nat.mod_mul_mod,pow_succ]
  refine ⟨seslem, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro G A B C s n hn hg ha h
    apply (seslem A B C s n ha).2.2
    intro x hx
    obtain ⟨f,hf⟩ := h x hx
    exact hf (zeroHom G n hn hg f)
  · intro b s d hd
    let _ : ∀ i, NeZero (d i) := fun i => ⟨Nat.ne_of_gt (hd i)⟩
    have val (ψ : Fin s → ℤ) (i) :
        (ext1ModMap s d hd ψ i).val = (ψ i : ZMod (d i)).val := by
      change (ψ i % (d i : ℤ)).toNat = _
      rw [← ZMod.val_intCast, Int.toNat_natCast]
    have eq (ψ χ : Fin s → ℤ) : ext1ModMap s d hd ψ = ext1ModMap s d hd χ ↔
        ∀ i, (d i : ℤ) ∣ ψ i - χ i := by
      rw [funext_iff]
      apply forall_congr'
      intro i
      rw [← Fin.val_inj, val, val, (ZMod.val_injective _).eq_iff, eq_comm,
        ZMod.intCast_eq_intCast_iff_dvd_sub]
    refine ⟨?_, ?_, ?_⟩
    · intro r
      refine ⟨fun i => (r i).val, ?_⟩
      funext i
      apply Fin.ext
      rw [val, Int.cast_natCast, ZMod.val_cast_of_lt (r i).isLt]
    · intro ψ χ
      rw [eq]
      constructor
      · rintro ⟨φ,h⟩ i
        exact ⟨_, h i⟩
      · intro h
        choose a ha using h
        refine ⟨fun j => if hj : j.val - b < s then a ⟨j.val - b,hj⟩ else 0, ?_⟩
        intro i
        simp [dualDiagMap, ha, i.isLt]
    · intro ψ χ i
      rw [val,val,val,Int.cast_add,ZMod.val_add]
  · exact fun _ _ _ _ => ⟨fun _ => 0, fun i => Fin.elim0 i⟩
  · intro A B f hf h n hn x hx
    apply hf
    rw [mz]
    apply h n hn
    unfold IsNTorsion
    rw [← mn, show nsmul A n x = A.zero from hx, mz]
  · intro p n hp hn hc
    let _ : Fact (1 < p) := ⟨hp.1⟩
    let u := ((n : ZMod p)⁻¹).val
    have hu : (u : ZMod p) * n = 1 := by
      rw [show (u : ZMod p) = (n : ZMod p)⁻¹ from ZMod.natCast_zmod_val _, mul_comm]
      exact ZMod.coe_mul_inv_eq_one n hc
    refine ⟨u, ZMod.val_lt _, ?_, ?_⟩
    · rw [← ZMod.val_natCast, Nat.cast_mul, hu, ZMod.val_one]
    · intro t
      cases n with
      | zero => omega
      | succ k =>
        rw [← ZMod.val_intCast, (show (1 : ℤ) = ↑(1 : ZMod p).val by rw [ZMod.val_one]; rfl)]
        apply congrArg Int.ofNat
        apply congrArg ZMod.val
        rw [kummerDerivEval, kummerPolyEval, mpow, mpow]
        simp only [Int.cast_mul, ZMod.intCast_mod, Int.cast_natCast, Int.cast_sub,
          Int.cast_one, ZMod.natCast_mod, Nat.cast_pow]
        rw [pow_succ]
        apply Eq.trans _ hu
        congr 1
        change (t : ZMod p) * ((k.succ : ZMod p) * (t : ZMod p)^k) -
          (k.succ : ZMod p) * ((t : ZMod p)^k * t - 1) = (k.succ : ZMod p)
        ring
  · intro p hp
    let _ : Fact p.Prime := ⟨Nat.prime_def.mpr hp⟩
    constructor
    · intro t
      cases p with
      | zero => have := hp.1; omega
      | succ k =>
        rw [kummerDerivEval, Int.emod_eq_zero_of_dvd (dvd_mul_right _ _)]
    · intro a
      rw [mpow, ← ZMod.val_natCast, Nat.cast_pow, ZMod.pow_card, ZMod.val_natCast]
  · refine ⟨⟨by decide,rfl⟩, ⟨by decide,rfl⟩, ⟨Prod.fst, ?_, ?_⟩, ?_⟩
    · exact ⟨rfl,rfl,fun _ _ => rfl,fun _ _ => rfl⟩
    · rintro φ ⟨hz,ho,ha,hm⟩
      have he := hm dualF2Eps dualF2Eps
      change φ dualF2Zero = (φ dualF2Eps && φ dualF2Eps) at he
      rw [hz, Bool.and_self] at he
      have ht := ha dualF2One dualF2Eps
      rw [ho, ← he] at ht
      funext x
      rcases x with ⟨_ | _, _ | _⟩
      · exact hz
      · exact he.symm
      · exact ho
      · exact ht
    · let Z := zmodAbGroup 2 (by decide)
      let s : ShortExactSeq trivialAbGroup Z Z :=
        { inj := ⟨fun _ => Z.zero, fun _ _ => (Z.zero_add _).symm⟩
          surj := ⟨id, fun _ _ => rfl⟩
          inj_injective := fun _ _ _ => rfl
          surj_surjective := fun x => ⟨x,rfl⟩
          exact_im_eq_ker := fun x => ⟨fun h => ⟨PUnit.unit,h.symm⟩, fun ⟨_,h⟩ => h.symm⟩ }
      refine ⟨s, fun f _ => mz f, ?_⟩
      intro h
      exact (by decide : (1 : Fin 2) ≠ 0) (h (1 : Fin 2) rfl)
