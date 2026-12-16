import OMAStatements.S_mo_361572
import Mathlib

/-!
Use identity and negative identity monodromy. The Weyl matrix inverts
diagonals, so its commutator with the square root gives the boundary.
An alternating form kills bar boundaries and evaluates to six times
its value on the ordered generators of the torus.
-/

open OMA.S_mo_361572 in
theorem OMA.solution : type_of% @OMA.S_mo_361572.main := by
  let W : TorusBundleOverPuncturedTorus :=
    ⟨sl2IntOne, ⟨-1, 0, 0, -1, by decide⟩, rfl⟩
  refine ⟨⟨W, ?_, ?_⟩, ?_, ?_, ?_⟩
  · intro R x y z u hu
    let _ : Add R.R := ⟨R.add⟩
    let _ : Mul R.R := ⟨R.mul⟩
    let _ : Neg R.R := ⟨R.neg⟩
    let _ : Zero R.R := ⟨R.zero⟩
    let _ : One R.R := ⟨R.one⟩
    let _ : CommRing R.R := CommRing.ofMinimalAxioms R.add_assoc R.zero_add R.add_left_neg
      R.mul_assoc R.mul_comm R.one_mul R.left_distrib
    let _ : Mul (SL2Mat R) := ⟨sl2Mul R⟩
    let _ : Inv (SL2Mat R) := ⟨sl2Inv R⟩
    let _ : One (SL2Mat R) := ⟨sl2One R⟩
    let _ : Group (SL2Mat R) := Group.ofLeftAxioms (SL2Grp R).mul_assoc
      (SL2Grp R).one_mul (SL2Grp R).mul_left_inv
    have ra : R.add = (· + ·) := rfl
    have rm : R.mul = (· * ·) := rfl
    have rn : R.neg = Neg.neg := rfl
    have rz : R.zero = 0 := rfl
    have mm : ∀ a b : SL2Mat R, a * b = sl2Mul R a b := fun _ _ => rfl
    have mi : ∀ a : SL2Mat R, a⁻¹ = sl2Inv R a := fun _ => rfl
    let U := diagMat R u
    let J : SL2Mat R := ⟨0, 1, -1, 0, by change (0 : R.R) * 0 + -(1 * -1) = 1; simp⟩
    have hj : ∀ M : SL2Mat R, M.b = 0 → M.c = 0 → J * M = M⁻¹ * J := by
      intro M hb hc
      simp [mm, mi, J, sl2Mul, sl2Inv, ra, rm, rn, hb, hc]
    have hs : U * U = diagMat R x := by
      change u.val * u.val = x.val at hu
      have h : u.val * u.inv = 1 := u.mul_inv
      have hx : x.val * x.inv = 1 := x.mul_inv
      have hi : u.inv * u.inv = x.inv := by
        calc
          _ = (u.inv * u.inv) * (x.val * x.inv) := by rw [hx, mul_one]
          _ = (u.val * u.inv) * (u.val * u.inv) * x.inv := by rw [← hu]; ring
          _ = _ := by rw [h, one_mul, one_mul]
      simp [mm, U, sl2Mul, diagMat, ra, rm, rz, hu, hi]
    have hc : U * (J * (U⁻¹ * (J⁻¹ * 1))) = diagMat R x := by
      have h := hj U rfl rfl
      have h' : J * U⁻¹ = U * J := by
        calc
          _ = U * (U⁻¹ * J) * U⁻¹ := by rw [mul_inv_cancel_left]
          _ = _ := by rw [← h, mul_assoc U, mul_inv_cancel_right]
      rw [mul_one, ← mul_assoc J, h', mul_inv_cancel_right, hs]
    let T := diagT3Rep R x y z
    let D : Int × Int → SL2Mat R := fun v => T.toFun (0, v)
    have dz : D (0, 0) = 1 := by
      change (1 : SL2Mat R) * 1 * 1 = 1
      simp
    have da (v w : Int × Int) : D (v.1 + w.1, v.2 + w.2) = D v * D w :=
      T.map_mul (0, v) (0, w)
    have dn (v : Int × Int) : D (-v.1, -v.2) = (D v)⁻¹ := by
      apply eq_inv_of_mul_eq_one_left
      rw [← da (-v.1, -v.2) v]
      simp [dz]
    let diag : SL2Mat R → Prop := fun M => M.b = 0 ∧ M.c = 0
    have dm (M N : SL2Mat R) (a : diag M) (b : diag N) : diag (M * N) := by
      simp [diag, mm, sl2Mul, ra, rm, a.1, a.2, b.1, b.2]
    have dp (t : UnitElem R) (i : Int) : diag ((SL2Grp R).zpow (diagMat R t) i) := by
      have hp (n : Nat) : diag ((SL2Grp R).npow (diagMat R t) n) := by
        induction n with
        | zero => exact ⟨rfl, rfl⟩
        | succ n ih => exact dm (diagMat R t) _ ⟨rfl, rfl⟩ ih
      cases i with
      | ofNat n => exact hp n
      | negSucc n =>
        let M : SL2Mat R := (SL2Grp R).npow (diagMat R t) (n + 1)
        have h : diag M := hp _
        change diag M⁻¹
        simp [diag, mi, sl2Inv, rn, h.1, h.2]
    have dd (v : Int × Int) : diag (D v) :=
      dm _ _ (dm 1 _ ⟨rfl, rfl⟩ (dp y v.1)) (dp z v.2)
    have ua (v : Int × Int) : U * D v = D v * U := by
      have h := dd v
      simp [mm, U, diagMat, sl2Mul, ra, rm, rz, h.1, h.2, mul_comm]
    have jb (v : Int × Int) : J * D v = D (-v.1, -v.2) * J := by
      rw [dn]
      exact hj _ (dd v).1 (dd v).2
    let L : SignedGen2 → SL2Mat R := fun s =>
      let M := match s.1 with | .a => U | .b => J
      if s.2 then M else M⁻¹
    let E : List SignedGen2 → SL2Mat R := List.foldr (fun s m => L s * m) 1
    have ec (s : SignedGen2) (w : List SignedGen2) : E (s :: w) = L s * E w := rfl
    have er (s : SignedGen2) (w : List SignedGen2) :
        E (reduceCons s w) = L s * E w := by
      cases w with
      | nil => rfl
      | cons t w =>
        simp only [reduceCons]
        split
        · rename_i h
          have e : L s = (L t)⁻¹ := by
            rcases s with ⟨ga,sg⟩
            rcases t with ⟨c,d⟩
            have e : ((ga,sg) == invertGen (c,d)) = true → (ga,sg) = invertGen (c,d) := by
              cases ga <;> cases sg <;> cases c <;> cases d <;> decide
            have ee := e h
            change L (ga,sg) = _
            rw [ee]
            cases c <;> cases d <;> simp [L, invertGen]
          rw [e, ec, inv_mul_cancel_left]
        · exact ec _ _
    have em (p q : FreeGroup2.G) :
        E (FreeGroup2.mul p q).word = E p.word * E q.word := by
      suffices ∀ w, E (actRawWord w q).word = E w * E q.word from this p.word
      intro w
      induction w with
      | nil => exact (one_mul _).symm
      | cons s w ih =>
        change E (reduceCons s (actRawWord w q).word) = _
        rw [er, ih, ec, mul_assoc]
    have ea (v : Int × Int) (w : List SignedGen2) :
        E w * D v = D (sl2IntAct (monodromyWord W w) v) * E w := by
      have ua' (r : Int × Int) : U⁻¹ * D r = D r * U⁻¹ :=
        (show Commute U (D r) from ua r).inv_left
      have jb' (r : Int × Int) : J⁻¹ * D r = D (-r.1, -r.2) * J⁻¹ := by
        have h := jb (-r.1, -r.2)
        simp only [neg_neg] at h
        rw [← mul_inv_cancel_right (D r) J, ← h, ← mul_assoc, inv_mul_cancel_left]
      induction w with
      | nil =>
        change (1 : SL2Mat R) * D v = D (sl2IntAct sl2IntOne v) * 1
        simp [sl2IntAct, sl2IntOne]
      | cons s w ih =>
        rw [ec, mul_assoc, ih, ← mul_assoc, ← mul_assoc _ (L s)]
        have ha (M : SL2IntMat) : sl2IntAct (sl2IntMul sl2IntOne M) v = sl2IntAct M v := by
          simp [sl2IntMul, sl2IntOne, sl2IntAct]
        have hb (M : SL2IntMat) : sl2IntAct (sl2IntMul W.Mb M) v =
            (-(sl2IntAct M v).1, -(sl2IntAct M v).2) := by
          simp [W, sl2IntMul, sl2IntAct, neg_add_rev, add_comm]
        rcases s with ⟨g,b⟩
        cases g <;> cases b
        · rw [monodromyWord, show sl2IntInv W.Ma = sl2IntOne from rfl, ha]
          exact congrArg (· * E w) (ua' _)
        · rw [monodromyWord, show W.Ma = sl2IntOne from rfl, ha]
          exact congrArg (· * E w) (ua _)
        · rw [monodromyWord, show sl2IntInv W.Mb = W.Mb from rfl, hb]
          exact congrArg (· * E w) (jb' _)
        · rw [monodromyWord, hb]
          exact congrArg (· * E w) (jb _)
    let ρ : GrpHom (pi1W W) (SL2Grp R) :=
      { toFun := fun p => D p.1 * E p.2.word
        map_mul := by
          rintro ⟨v,p⟩ ⟨w,q⟩
          let r := sl2IntAct (monodromyWord W p.word) w
          change D (v.1 + r.1, v.2 + r.2) * E (FreeGroup2.mul p q).word =
            D v * E p.word * (D w * E q.word)
          rw [da v r, em, mul_assoc, mul_assoc, ← mul_assoc (E p.word), ea, mul_assoc] }
    refine ⟨ρ, ?_, ?_⟩
    · rintro ⟨i,j,k⟩
      have ep (n : Nat) : E (FreeGroup2.npow boundaryLoopF2 n).word =
          (SL2Grp R).npow (diagMat R x) n := by
        induction n with
        | zero => rfl
        | succ n ih =>
          rw [Grp.npow, em, show E boundaryLoopF2.word = diagMat R x from hc, ih]
          rfl
      have ez : E (FreeGroup2.zpow boundaryLoopF2 i).word =
          (SL2Grp R).zpow (diagMat R x) i := by
        cases i with
        | ofNat n => exact ep n
        | negSucc n =>
          let p := FreeGroup2.npow boundaryLoopF2 (n + 1)
          refine Eq.trans ?_ (congrArg (fun M : SL2Mat R => M⁻¹) (ep (n + 1)))
          change E (FreeGroup2.inv p).word = (E p.word)⁻¹
          apply eq_inv_of_mul_eq_one_left
          rw [← em, FreeGroup2.mul_left_inv]
          rfl
      change D (j,k) * E (FreeGroup2.zpow boundaryLoopF2 i).word = T.toFun (i,j,k)
      rw [ez, show (SL2Grp R).zpow (diagMat R x) i = T.toFun (i,0,0) from by
        let P : SL2Mat R := (SL2Grp R).zpow (diagMat R x) i
        change P = P * 1 * 1
        simp]
      exact (T.map_mul (0,j,k) (i,0,0)).symm.trans (by simp [Z3Grp])
    · intro h he
      change D (0,0) * (U * 1) * (D (0,0) * (J * 1)) =
        D (0,0) * (J * 1) * (D (0,0) * (U * 1)) at he
      apply h
      simp only [dz, one_mul, mul_one] at he
      have e := congrArg SL2Mat.b he
      simpa [mm, sl2Mul, U, J, diagMat, ra, rm, rz] using e
  · intro A ha f
    let a : (pi1W W).G := ((0,0),genA)
    let b : (pi1W W).G := ((0,0),genB)
    let c := (boundaryIncl W).toFun z3e1
    have e : (pi1W W).mul c ((pi1W W).mul b a) = (pi1W W).mul a b := rfl
    have h := congrArg f.toFun e
    rw [f.map_mul, f.map_mul, f.map_mul, ha (f.toFun b), ha (f.toFun c)] at h
    have t := congrArg (A.mul (A.inv (A.mul (f.toFun a) (f.toFun b)))) h
    rw [← A.mul_assoc, A.mul_left_inv, A.one_mul] at t
    exact t
  · intro G ι h A _ f ω
    obtain ⟨d,hd⟩ := h
    let φ : G.G × G.G × G.G → Int := fun t =>
      ω.eval (f.toFun t.1) (f.toFun t.2.1) (f.toFun t.2.2)
    have hz (l : BarChain4 G) : evalChain3Fn φ (barBoundary4 G l) = 0 := by
      induction l with
      | nil => rfl
      | cons t l ih =>
        rcases t with ⟨n,a,b,c,e⟩
        simp only [barBoundary4, barBoundary4Gen, List.cons_append, List.nil_append,
          evalChain3Fn, ih, φ, f.map_mul, ω.add_left, ω.add_mid, ω.add_right]
        ring
    have h12 (a b c) : ω.eval b a c = -ω.eval a b c := by
      have e := ω.alt_12 (A.mul a b) c
      rw [ω.add_left, ω.add_mid, ω.add_mid, ω.alt_12, ω.alt_12] at e
      omega
    have h23 (a b c) : ω.eval a c b = -ω.eval a b c := by
      have e := ω.alt_23 a (A.mul b c)
      rw [ω.add_mid, ω.add_right, ω.add_right, ω.alt_23, ω.alt_23] at e
      omega
    have e := (hd φ).trans (hz d)
    simp only [t3Cycle, evalChain3Fn, φ] at e
    let a := f.toFun (ι.toFun z3e1)
    let b := f.toFun (ι.toFun z3e2)
    let c := f.toFun (ι.toFun z3e3)
    linarith [h12 a b c, h23 a b c, h12 a c b, h23 b a c, h12 b c a]
  · rintro ⟨a,b,c⟩ ⟨d,e,f⟩
    exact Prod.ext (add_comm a d) (Prod.ext (add_comm b e) (add_comm c f))
  · let ω : AltTrilinearForm Z3Grp :=
      { eval := fun a b c => a.1 * (b.2.1 * c.2.2 - b.2.2 * c.2.1) +
          a.2.1 * (b.2.2 * c.1 - b.1 * c.2.2) + a.2.2 * (b.1 * c.2.1 - b.2.1 * c.1)
        add_left := by intros; dsimp [Z3Grp]; ring
        add_mid := by intros; dsimp [Z3Grp]; ring
        add_right := by intros; dsimp [Z3Grp]; ring
        alt_12 := by intros; ring
        alt_23 := by intros; ring
        alt_13 := by intros; ring }
    exact ⟨ω, rfl⟩
