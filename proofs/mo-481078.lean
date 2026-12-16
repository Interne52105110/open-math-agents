import OMAStatements.S_mo_481078
import Mathlib

/-!
Compare representatives at levels n and n times e by taking powers.
The period factors cancel in the quotient, including when e is one.
Testing on toric torsion and lifting arbitrary periods gives nondegeneracy.
-/

open OMA.S_mo_481078 in
theorem OMA.solution : type_of% @OMA.S_mo_481078.main := by
  have core (D : UniformizationDatum) :
      (∀ (n : Nat),
      ((∀ r1 r2 : TorsionRep D n, TorsionEq D n r1 r2 → ModNEq D.L n r1.lam r2.lam) ∧
       (∀ r : TorsionRep D n,
         ModNEq D.L n D.L.zero r.lam ↔ ∃ t : TTors D n, TorsionEq D n (inclT D n t) r)) ∧
      ((∀ u : DualTorsionRep D n, ∀ r : TorsionRep D n,
          D.G.mpow (weilRep D n u r) n = D.G.one) ∧
       (∀ u1 u2 : DualTorsionRep D n, ∀ r1 r2 : TorsionRep D n,
          DualTorsionEq D n u1 u2 → TorsionEq D n r1 r2 →
            weilRep D n u1 r1 = weilRep D n u2 r2) ∧
       (∀ u1 u2 u3 : DualTorsionRep D n, ∀ r : TorsionRep D n,
          DualTorsionProd D n u1 u2 u3 →
            weilRep D n u3 r = D.G.mul (weilRep D n u1 r) (weilRep D n u2 r)) ∧
       (∀ u : DualTorsionRep D n, ∀ r1 r2 r3 : TorsionRep D n,
          TorsionProd D n r1 r2 r3 →
            weilRep D n u r3 = D.G.mul (weilRep D n u r1) (weilRep D n u r2))) ∧
      
      ((∀ s : TDualTors D n, ∀ r : TorsionRep D n,
          weilRep D n (inclTDual D n s) r = evalPairing D n s r.lam) ∧
       (∀ s : TDualTors D n, ∀ l1 l2 : D.L.carrier,
          ModNEq D.L n l1 l2 → evalPairing D n s l1 = evalPairing D n s l2) ∧
       (∀ s : TDualTors D n, ∀ t : TTors D n,
          weilRep D n (inclTDual D n s) (inclT D n t) = D.G.one) ∧
       (∀ u : DualTorsionRep D n, ∀ t : TTors D n,
          weilRep D n u (inclT D n t) = D.G.inv (t.t.toFun u.ch))) ∧
      (HasNRoots D n → TorsionSeparates D n →
        (∀ u : DualTorsionRep D n,
          (∀ r : TorsionRep D n, weilRep D n u r = D.G.one) →
            ∃ m0 : D.M.carrier, ∀ l, u.s.toFun l = D.q m0 l) ∧
        (∀ r : TorsionRep D n,
          (∀ u : DualTorsionRep D n, weilRep D n u r = D.G.one) →
            ∃ l0 : D.L.carrier, ∀ m, r.t.toFun m = D.q m l0))) ∧
      (∀ (ell : Nat),
      (∀ u : DualTateSeq D ell, ∀ a : TateSeq D ell, ∀ k : Nat,
        D.G.mpow (weilRep D (ell ^ (k + 1)) (u.level (k + 1)) (a.level (k + 1))) ell =
          weilRep D (ell ^ k) (u.level k) (a.level k)) ∧
      (∀ s : ToricDualTateSeq D ell, ∀ a : TateSeq D ell, ∀ k : Nat,
        weilRep D (ell ^ k) ((inclToricDualTate D ell s).level k) (a.level k) =
          evalPairing D (ell ^ k) (s.level k) (a.level k).lam ∧
        ModNEq D.L (ell ^ k) (a.level k).lam (a.level (k + 1)).lam) ∧
      (∀ s : ToricDualTateSeq D ell, ∀ t : ToricTateSeq D ell, ∀ k : Nat,
        weilRep D (ell ^ k) ((inclToricDualTate D ell s).level k)
          ((inclToricTate D ell t).level k) = D.G.one)) := by
    let _ : One D.G.carrier := ⟨D.G.one⟩
    let _ : Mul D.G.carrier := ⟨D.G.mul⟩
    let _ : Inv D.G.carrier := ⟨D.G.inv⟩
    let _ : CommGroup D.G.carrier :=
      { Group.ofRightAxioms D.G.mul_assoc (fun x => (D.G.mul_comm _ _).trans (D.G.one_mul x))
          D.G.mul_inv with mul_comm := D.G.mul_comm }
    have one : D.G.one = 1 := rfl
    have mul : D.G.mul = (· * ·) := rfl
    have inv : D.G.inv = (·⁻¹) := rfl
    have pw (x : D.G.carrier) (n : Nat) : D.G.mpow x n = x ^ n := by
      induction n with
      | zero => rfl
      | succ n ih => simp only [MultGrp.mpow, ih, pow_succ, mul]
    have hn {A : AbGrp} (f : AbHom A D.G) (n : Nat) (x : A.carrier) :
        f.toFun (A.nsmul n x) = f.toFun x ^ n := by
      induction n with
      | zero => exact f.map_zero
      | succ n ih => simp only [AbGrp.nsmul, f.map_add, ih, pow_succ, mul]
    have ql (n : Nat) (m : D.M.carrier) (l : D.L.carrier) :
        D.q (D.M.nsmul n m) l = D.q m l ^ n :=
      hn (A := D.M) ⟨fun x => D.q x l, D.q_zero_left l, fun a b => D.q_add_left a b l⟩ n m
    have qr (n : Nat) (m : D.M.carrier) (l : D.L.carrier) :
        D.q m (D.L.nsmul n l) = D.q m l ^ n :=
      hn (A := D.L) ⟨D.q m, D.q_zero_right m, D.q_add_right m⟩ n l
    have pr {n} (r : TorsionRep D n) (m) : r.t.toFun m ^ n = D.q m r.lam :=
      (pw _ _).symm.trans (r.pow_eq m)
    have pu {n} (u : DualTorsionRep D n) (l) : u.s.toFun l ^ n = D.q u.ch l :=
      (pw _ _).symm.trans (u.pow_eq l)
    have shiftR {n k} (e : Nat) (he : n * e = k)
        (r : TorsionRep D n) (v : TorsionRep D k) (l)
        (h : ∀ m, v.t.toFun m ^ e = r.t.toFun m * D.q m l) :
        v.lam = D.L.add r.lam (D.L.nsmul n l) := by
      apply D.iota_inj
      intro m
      have b : v.t.toFun m ^ (n * e) = D.q m v.lam := (congrArg (fun j : Nat => v.t.toFun m ^ j) he).trans (pr v m)
      rw [Nat.mul_comm, pow_mul, h, mul_pow, pr] at b
      rw [← b, D.q_add_right, qr, mul]
    have transPair {n k} (e : Nat) (he : n * e = k)
        (u : DualTorsionRep D n) (w : DualTorsionRep D k)
        (r : TorsionRep D n) (v : TorsionRep D k) (m : D.M.carrier) (l : D.L.carrier)
        (g : ∀ a, w.s.toFun a ^ e = u.s.toFun a * D.q m a)
        (h : ∀ b, v.t.toFun b ^ e = r.t.toFun b * D.q b l) :
        weilRep D k w v ^ e = weilRep D n u r := by
      have hc : w.ch = D.M.add u.ch (D.M.nsmul n m) := by
        apply D.iotaDual_inj
        intro a
        have b : w.s.toFun a ^ (n * e) = D.q w.ch a := (congrArg (fun j : Nat => w.s.toFun a ^ j) he).trans (pu w a)
        rw [ Nat.mul_comm, pow_mul, g, mul_pow, pu] at b
        rw [← b, D.q_add_left, ql, mul]
      simp only [weilRep, mul, inv, mul_pow, inv_pow, g, h, shiftR e he r v l h, hc,
        u.s.map_add, r.t.map_add, hn, pu, pr, D.q_add_right, D.q_add_left, ql, qr]
      rw [← div_eq_mul_inv, ← div_eq_mul_inv, div_eq_div_iff_mul_eq_mul]
      ac_rfl
    have ev {n} (s : TDualTors D n) (r : TorsionRep D n) :
        weilRep D n (inclTDual D n s) r = evalPairing D n s r.lam := by
      simp [weilRep, inclTDual, evalPairing, r.t.map_zero, mul, inv, one]
    have et {n} (u : DualTorsionRep D n) (t : TTors D n) :
        weilRep D n u (inclT D n t) = D.G.inv (t.t.toFun u.ch) := by
      simp only [weilRep, inclT, u.s.map_zero, D.G.one_mul]
    have both {n} (s : TDualTors D n) (t : TTors D n) :
        weilRep D n (inclTDual D n s) (inclT D n t) = D.G.one :=
      (ev s (inclT D n t)).trans s.s.map_zero
    constructor
    · intro n
      have modR (r v : TorsionRep D n) (h : TorsionEq D n r v) :
          ModNEq D.L n r.lam v.lam := by
        obtain ⟨l,h⟩ := h
        exact ⟨l, shiftR 1 (Nat.mul_one _) r v l (fun b => (pow_one _).trans (h b))⟩
      refine ⟨⟨modR, ?_⟩, ⟨?_, ?_, ?_, ?_⟩, ⟨@ev n, ?_, @both n, @et n⟩, ?_⟩
      · intro r
        constructor
        · rintro ⟨l,hl⟩
          rw [D.L.zero_add] at hl
          let f : AbHom D.M D.G :=
            ⟨fun m => r.t.toFun m / D.q m l,
              by simp [r.t.map_zero, D.q_zero_left, one],
              fun a b => by rw [r.t.map_add, D.q_add_left, mul, mul_div_mul_comm]⟩
          have ht (m) : D.G.mpow (f.toFun m) n = D.G.one := by
            simp [f, pw, div_pow, pr, hl, qr, one]
          refine ⟨⟨f,ht⟩, l, fun m => ?_⟩
          exact (div_mul_cancel (r.t.toFun m) (D.q m l)).symm
        · rintro ⟨t,ht⟩
          exact modR (inclT D n t) r ht
      · intro u r
        rw [pw, weilRep, mul, inv, mul_pow, inv_pow, pu, pr, mul_inv_cancel, one]
      · rintro u w r v ⟨m,g⟩ ⟨l,h⟩
        exact ((pow_one _).symm.trans (transPair 1 (Nat.mul_one _) u w r v m l
          (fun a => (pow_one _).trans (g a)) (fun b => (pow_one _).trans (h b)))).symm
      · rintro u v w r ⟨g,h⟩
        simp only [weilRep, g, h, r.t.map_add, mul, inv, mul_inv_rev]
        ac_rfl
      · rintro u r v w ⟨g,h⟩
        simp only [weilRep, g, h, u.s.map_add, mul, inv, mul_inv_rev]
        ac_rfl
      · rintro s a b ⟨l,rfl⟩
        rw [evalPairing, evalPairing, s.s.map_add, hn, ← pw, s.is_tors, D.G.mul_comm, D.G.one_mul]
      · intro roots sep
        have eq {u : DualTorsionRep D n} {r : TorsionRep D n}
            (h : weilRep D n u r = D.G.one) : u.s.toFun r.lam = r.t.toFun u.ch := by
          rw [weilRep, mul, inv, one, mul_inv_eq_one] at h
          exact h
        constructor
        · intro u h
          obtain ⟨m,hm⟩ := sep.1 u.ch (fun t => (eq (h (inclT D n t))).symm.trans u.s.map_zero)
          rw [D.M.zero_add] at hm
          refine ⟨m, fun l => ?_⟩
          obtain ⟨r,rfl⟩ := roots.1 l
          rw [eq (h r), hm, hn, pr]
        · intro r h
          obtain ⟨l,hl⟩ := sep.2 r.lam (fun s => (eq (h (inclTDual D n s))).trans r.t.map_zero)
          rw [D.L.zero_add] at hl
          refine ⟨l, fun m => ?_⟩
          obtain ⟨u,rfl⟩ := roots.2 m
          rw [← eq (h u), hl, hn, pu]
    · intro e
      refine ⟨?_, ?_, fun s t k => both (s.level k) (t.level k)⟩
      · intro u a k
        obtain ⟨m,g⟩ := u.compat k
        obtain ⟨l,h⟩ := a.compat k
        rw [pw]
        exact transPair e (pow_succ e k).symm (u.level k) (u.level (k+1)) (a.level k) (a.level (k+1)) m l
          (fun x => (pw _ _).symm.trans (g x)) (fun x => (pw _ _).symm.trans (h x))
      · intro s a k
        obtain ⟨l,h⟩ := a.compat k
        exact ⟨ev (s.level k) (a.level k), l, shiftR e (pow_succ e k).symm (a.level k) (a.level (k+1)) l
          (fun x => (pw _ _).symm.trans (h x))⟩
  refine ⟨fun D => (core D).1, fun D => (core D).2, ?_⟩
  intro D h n _ r u g e
  rw [weilRep, ← e, g, D.G.mul_inv]
