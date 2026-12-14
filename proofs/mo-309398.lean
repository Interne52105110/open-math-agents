import OMAStatements.S_mo_309398
import Mathlib

/-!
The Peiffer identity gives centrality, and equivariance gives normality.
Descend the action by choosing representatives modulo the boundary image.
For the final example use the sign action on the integers and ordinary
multiplication as the homotopy.
-/

open OMA.S_mo_309398 in
theorem OMA.solution : type_of% @OMA.S_mo_309398.main := by
  classical
  let groupOf (G : Grp) : Group G.carrier :=
    let _ : Mul G.carrier := ⟨G.mul⟩
    let _ : Inv G.carrier := ⟨G.inv⟩
    let _ : One G.carrier := ⟨G.one⟩
    Group.ofLeftAxioms G.mul_assoc G.one_mul G.inv_mul
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro X
    let _ := groupOf X.G
    let _ := groupOf X.H
    refine ⟨?_, fun g h => ⟨_, X.equivar g h⟩, ?_⟩
    · intro a b ha
      have h := X.peiffer a b
      rw [ha, X.act_one] at h
      change b = a * b * a⁻¹ at h
      exact (mul_inv_eq_iff_eq_mul.mp h.symm)
    · intro g h hh
      rw [X.equivar, hh]
      change g * 1 * g⁻¹ = (1 : X.G.carrier)
      simp
  · intro X
    let _ := groupOf X.G
    let _ := groupOf X.H
    let d : X.H.carrier →* X.G.carrier := MonoidHom.mk' X.bd X.bd_mul
    let N := d.range
    have hn : N.Normal := by
      constructor
      rintro x ⟨a, rfl⟩ g
      exact ⟨_, X.equivar g a⟩
    let q := QuotientGroup.mk' N
    let Q : Grp := ⟨X.G.carrier ⧸ N, 1, (· * ·), Inv.inv, mul_assoc, one_mul, inv_mul_cancel⟩
    have sur : Function.Surjective q := QuotientGroup.mk'_surjective N
    have ker : ∀ g, q g = 1 ↔ ∃ h, X.bd h = g := fun g => QuotientGroup.eq_one_iff g
    refine ⟨Q, q, map_mul q, sur, ker, ?_, ?_, ?_⟩
    · intro V R
      obtain ⟨s, hs⟩ := sur.hasRightInverse
      have well : ∀ x y, q x = q y → ∀ v, R.rep.rho x v = R.rep.rho y v := by
        intro x y he v
        obtain ⟨a, ha⟩ := (ker (x * y⁻¹)).mp (by rw [map_mul, map_inv, he, mul_inv_cancel])
        have hx : x = X.G.mul (X.bd a) y := by
          rw [ha]
          exact (inv_mul_cancel_right x y).symm
        rw [hx, R.rep.rho_mul, R.triv_bd]
      have lift : ∀ g v, R.rep.rho (s (q g)) v = R.rep.rho g v :=
        fun g => well _ _ (hs (q g))
      let S : GrpRep Q V :=
        { rho := fun y => R.rep.rho (s y)
          rho_add := fun y => R.rep.rho_add (s y)
          rho_one := fun v => (well (s 1) 1 ((hs 1).trans (map_one q).symm) v).trans
            (R.rep.rho_one v)
          rho_mul := fun y z v =>
            (well (s (y * z)) (s y * s z) (by rw [hs, map_mul, hs, hs]) v).trans
              (R.rep.rho_mul _ _ _) }
      refine ⟨S, lift, ?_⟩
      intro S' h y v
      obtain ⟨g, rfl⟩ := sur y
      exact (h g v).trans (lift g v).symm
    · intro V S
      let R : GrpRep X.G V :=
        { rho := fun g => S.rho (q g)
          rho_add := fun g => S.rho_add (q g)
          rho_one := fun v => by
            change S.rho (q 1) v = v
            rw [map_one]
            exact S.rho_one v
          rho_mul := fun g h v => by
            change S.rho (q (g * h)) v = _
            rw [map_mul]
            exact S.rho_mul _ _ _ }
      refine ⟨⟨R, ?_⟩, fun _ _ => rfl⟩
      intro a v
      change S.rho (q (X.bd a)) v = v
      rw [(ker _).mpr ⟨a, rfl⟩]
      exact S.rho_one v
    · intro V W R T S U h k f
      constructor
      · intro hf y v
        obtain ⟨g, rfl⟩ := sur y
        rw [h, k, hf]
      · intro hf g v
        rw [← h, ← k, hf]
  · intro X T
    refine ⟨fun h v => ⟨_, T.d_s h v⟩, ?_, ?_, ?_, ?_, fun g a v _ => T.s_equiv g a v⟩
    · intro h v hv
      let A := T.V1
      have cancel : ∀ x y z, A.add x z = A.add y z → x = y := by
        intro x y z he
        have e := congrArg (fun t => A.add t (A.neg z)) he
        rw [A.add_assoc, A.add_assoc, A.add_neg, A.add_comm x, A.add_comm y,
          A.zero_add, A.zero_add] at e
        exact e
      have hz := T.s_add h T.V0.zero T.V0.zero
      rw [T.V0.zero_add] at hz
      have he := cancel _ A.zero _ (hz.symm.trans (A.zero_add _).symm)
      apply cancel _ _ (T.V1.neg v)
      rw [← T.s_d, hv, he, T.V1.add_neg]
    · intro a v ha
      rw [T.d_s, ha, T.R0.rho_one, T.V0.add_neg]
    · intro a v ha
      rw [T.s_d, ha, T.R1.rho_one, T.V1.add_neg]
    · intro a b v _ hb
      rw [T.s_mul, hb, T.R0.rho_one]
  · intro X V R
    let U : AbGrp := ⟨Unit, (), fun _ _ => (), id, by decide, by decide, by decide, by decide⟩
    let S : GrpRep X.G U := ⟨fun _ _ => (), fun _ _ _ => rfl, fun _ => rfl,
      fun _ _ _ => rfl⟩
    have hz : ∀ g, R.rep.rho g V.zero = V.zero := by
      intro g
      have h := R.rep.rho_add g V.zero V.zero
      rw [V.zero_add] at h
      have e := congrArg (fun t => V.add t (V.neg (R.rep.rho g V.zero))) h
      rw [V.add_assoc, V.add_neg, V.add_comm _ V.zero, V.zero_add] at e
      exact e.symm
    let T : TwoRep X :=
      { V0 := V, V1 := U, R0 := R.rep, R1 := S
        d := ⟨⟨fun _ => V.zero, fun _ _ => (V.zero_add _).symm⟩, fun g _ => (hz g).symm⟩
        s := fun _ _ => ()
        s_add := fun _ _ _ => rfl
        d_s := fun h v => by rw [R.triv_bd, V.add_neg]
        s_d := fun _ _ => rfl
        s_mul := fun _ _ _ => rfl
        s_equiv := fun _ _ _ => rfl }
    exact ⟨T, id, fun _ _ h => h, fun y => ⟨y, rfl⟩, fun _ _ => rfl,
      fun _ _ => rfl, fun _ => rfl, fun _ _ => rfl⟩
  · let G : Grp := ⟨Bool, false, Bool.xor, id, by decide, by decide, by decide⟩
    let H : Grp := ⟨ℤ, 0, (· + ·), Neg.neg, add_assoc, zero_add, neg_add_cancel⟩
    let V : AbGrp := ⟨ℤ, 0, (· + ·), Neg.neg, add_assoc, add_comm, zero_add, add_neg_cancel⟩
    let act (g : Bool) (x : ℤ) := if g then -x else x
    have ha : ∀ g x y, act g (x + y) = act g x + act g y := by
      intro g x y
      cases g <;> simp [act, add_comm]
    have hm : ∀ g h x, act (Bool.xor g h) x = act g (act h x) := by
      intro g h x
      cases g <;> cases h <;> simp [act]
    let X : CrossedMod :=
      { G := G, H := H, bd := fun _ => false, bd_mul := fun _ _ => rfl
        act := act, act_one := fun _ => rfl, act_mul_g := hm, act_mul_h := ha
        equivar := fun g _ => by cases g <;> rfl
        peiffer := fun a b => by
          change (b : ℤ) = a + b + -a
          abel }
    let S : GrpRep X.G V := ⟨act, ha, fun _ => rfl, hm⟩
    let R : GrpRep X.G V := ⟨fun _ x => x, fun _ _ _ => rfl, fun _ => rfl, fun _ _ _ => rfl⟩
    let T : TwoRep X :=
      { V0 := V, V1 := V, R0 := R, R1 := S
        d := ⟨⟨fun _ => (0 : ℤ), fun _ _ => rfl⟩, fun _ _ => rfl⟩
        s := fun a v => (a : ℤ) * v
        s_add := fun a u v => mul_add (a : ℤ) u v
        d_s := fun _ v => (add_neg_cancel (v : ℤ)).symm
        s_d := fun a v => (mul_zero (a : ℤ)).trans (add_neg_cancel (v : ℤ)).symm
        s_mul := fun a b v => add_mul (a : ℤ) b v
        s_equiv := fun g a v => by
          change act g a * v = act g (a * v)
          cases g
          · rfl
          · exact neg_mul _ _ }
    exact ⟨X, T, ⟨true, Bool.noConfusion, fun _ => Bool.noConfusion⟩,
      ⟨(1 : ℤ), one_ne_zero, rfl⟩, ⟨true, (1 : ℤ), rfl, show (-1 : ℤ) ≠ 1 by decide⟩,
      ⟨(1 : ℤ), (1 : ℤ), rfl, show (1 : ℤ) * 1 ≠ 0 by decide⟩,
      ⟨true, (1 : ℤ), rfl, show (-1 : ℤ) ≠ 1 by decide⟩⟩
