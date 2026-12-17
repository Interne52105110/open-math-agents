import OMAStatements.S_mo_239330
import Mathlib

/-!
For an orthogonal metric the two Koszul tests are negatives of the
corresponding Lie derivatives. Polarization recovers the horizontal
bilinear equation. The converse uses the projected sum of the forms.
-/

open OMA.S_mo_239330 in
theorem OMA.solution : type_of% @OMA.S_mo_239330.main := by
  intro R E L D H h th ph dist
  let _ : Zero R := ⟨L.rZero⟩
  let _ : Add R := ⟨L.rAdd⟩
  let _ : Neg R := ⟨L.rNeg⟩
  let _ : AddCommGroup R :=
    { add := L.rAdd
      zero := L.rZero
      neg := L.rNeg
      add_assoc := L.rAdd_assoc
      add_comm := L.rAdd_comm
      zero_add := L.rZero_add
      add_zero := fun x => (L.rAdd_comm x L.rZero).trans (L.rZero_add x)
      neg_add_cancel := fun x => (L.rAdd_comm _ x).trans (L.rAdd_neg x)
      nsmul := nsmulRec
      zsmul := zsmulRec }
  have ra (x y) : L.rAdd x y = x + y := rfl
  have rn (x) : L.rNeg x = -x := rfl
  have rz : L.rZero = 0 := rfl
  have act0 (X) : L.act X L.rZero = L.rZero := by
    have e := L.act_add_right X L.rZero L.rZero
    rw [L.rZero_add, ra] at e
    symm
    exact add_left_cancel (show L.act X L.rZero + 0 = L.act X L.rZero + L.act X L.rZero by
      rw [add_zero]; exact e)
  have right (g : SymForm L) (X Y Z) :
      g.val X (L.eAdd Y Z) = L.rAdd (g.val X Y) (g.val X Z) := by
    rw [g.symm, g.add_left, g.symm Y, g.symm Z]
  have hor (S : Splitting L) (X) : IsHoriz S (S.projH X) :=
    ⟨S.projH_idem X, S.projV_projH X⟩
  have ver (S : Splitting L) (X) : IsVert S (S.projV X) :=
    ⟨S.projV_idem X, S.projH_projV X⟩
  have polar (S : Splitting L) (V) (diag : ∀ X, IsHoriz S X →
      lieDerivH L S h V X X = L.rZero) (X Y) (hx : IsHoriz S X) (hy : IsHoriz S Y) :
      lieDerivH L S h V X Y = L.rZero := by
    have zz : L.eAdd L.eZero L.eZero = L.eZero := by
      have e := S.decomp (S.projH (S.projV X))
      rw [S.projH_idem, S.projV_projH, S.projH_projV] at e
      exact e
    have hs : IsHoriz S (L.eAdd X Y) :=
      ⟨by rw [S.projH_add, hx.1, hy.1], by rw [S.projV_add, hx.2, hy.2, zz]⟩
    have ba (U W Z) : h.val (S.projH (L.bracket V (L.eAdd U W))) Z =
        L.rAdd (h.val (S.projH (L.bracket V U)) Z) (h.val (S.projH (L.bracket V W)) Z) := by
      rw [L.bracket_skew (L.eAdd U W) V, S.projH_neg, h.neg_left,
        L.bracket_add_left, S.projH_add, h.add_left, L.bracket_skew U V,
        L.bracket_skew W V, S.projH_neg, S.projH_neg, h.neg_left, h.neg_left]
      simp only [rn, ra, neg_add]
    apply L.rTwo_cancel
    calc
      _ = lieDerivH L S h V (L.eAdd X Y) (L.eAdd X Y) +
          -(lieDerivH L S h V X X) + -(lieDerivH L S h V Y Y) := by
        unfold lieDerivH rSub
        rw [h.symm X (S.projH (L.bracket V Y)), h.symm X (S.projH (L.bracket V X)),
          h.symm Y (S.projH (L.bracket V Y)),
          h.symm (L.eAdd X Y) (S.projH (L.bracket V (L.eAdd X Y)))]
        simp only [ba, h.add_left, right, h.symm Y X, L.act_add_right]
        simp only [ra, rn]
        abel
      _ = _ := by rw [diag _ hs, diag _ hx, diag _ hy, rz, neg_zero, add_zero, add_zero]
  have tests (S : Splitting L) (g v : SymForm L) (inv : IsInvolutive S)
      (orth : ∀ X V, IsHoriz S X → IsVert S V → g.val X V = L.rZero)
      (gh : ∀ Z X, IsHoriz S X → g.val Z X = h.val (S.projH Z) X)
      (gv : ∀ Z V, IsVert S V → g.val Z V = v.val (S.projV Z) V) :
      (IsBundleLike L S g ↔ IsTransverselyInvariant L S h) ∧
      (IsTotallyGeodesic L S g ↔ IsHorizontallyParallel L S v) := by
    have b (X V) (hx : IsHoriz S X) (hv : IsVert S V) :
        koszul L g X X V = -lieDerivH L S h V X X := by
      unfold koszul lieDerivH rSub
      rw [orth X V hx hv, act0, L.bracket_self, g.zero_left, L.bracket_skew V X,
        g.neg_left, gh X X hx, gh _ X hx, hx.1, h.symm X (S.projH (L.bracket V X))]
      simp only [ra, rn, rz]
      abel
    have t (U V X) (hu : IsVert S U) (hv : IsVert S V) (hx : IsHoriz S X) :
        koszul L g U V X = -lieDerivV L S v X U V := by
      unfold koszul lieDerivV rSub
      rw [g.symm V X, g.symm U X, orth X V hx hv, orth X U hx hu, act0, act0,
        g.symm (L.bracket U V) X, orth X _ hx (inv U V hu hv),
        L.bracket_skew X U, L.bracket_skew X V, g.neg_left, g.neg_left,
        gv U V hv, hu.1, gv _ V hv, gv _ U hu, v.symm U (S.projV (L.bracket X V))]
      simp only [ra, rn, rz]
      abel
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
    · intro hb V X Y hv hx hy
      refine polar S V ?_ X Y hx hy
      intro Z hz
      have e := hb Z V hz hv
      rw [b Z V hz hv, rz, neg_eq_zero] at e
      exact e
    · intro hi X V hx hv
      rw [b X V hx hv, hi V X X hv hx hx, rz, neg_zero]
    · intro ht X U V hx hu hv
      have e := ht U V X hu hv hx
      rw [t U V X hu hv hx, rz, neg_eq_zero] at e
      exact e
    · intro hp U V X hu hv hx
      rw [t U V X hu hv hx, hp X U V hx hu hv, rz, neg_zero]
  constructor
  · rintro ⟨S, g, ad, inv, tg, pg, agree, orth, hb, ht⟩
    have o (X V) (hx : IsHoriz S X) := orth X V ((ad.1 X).mp hx)
    have gh (Z X) (hx : IsHoriz S X) : g.val Z X = h.val (S.projH Z) X := by
      calc
        _ = g.val (L.eAdd (S.projH Z) (S.projV Z)) X := by rw [S.decomp]
        _ = _ := by
          rw [g.add_left, g.symm (S.projV Z), o X _ hx (ver S Z),
            agree _ _ ((ad.1 _).mp (hor S Z)) ((ad.1 _).mp hx), ra, rz, add_zero]
    have gv (Z V) (hv : IsVert S V) : g.val Z V = g.val (S.projV Z) V := by
      calc
        _ = g.val (L.eAdd (S.projH Z) (S.projV Z)) V := by rw [S.decomp]
        _ = _ := by rw [g.add_left, o _ V (hor S Z) hv, L.rZero_add]
    have e := tests S g g inv o gh gv
    exact ⟨S, ad, inv, e.1.mp hb, g, tg, fun p X _ => pg p X trivial, e.2.mp ht⟩
  · rintro ⟨S, ad, inv, hi, v, tv, pv, hp⟩
    let g := orthSum S h v
    have gh (Z X) (hx : IsHoriz S X) : g.val Z X = h.val (S.projH Z) X := by
      change L.rAdd (h.val (S.projH Z) (S.projH X)) (v.val (S.projV Z) (S.projV X)) = _
      rw [hx.1, hx.2, v.symm, v.zero_left, ra, rz, add_zero]
    have gv (Z V) (hv : IsVert S V) : g.val Z V = v.val (S.projV Z) V := by
      change L.rAdd (h.val (S.projH Z) (S.projH V)) (v.val (S.projV Z) (S.projV V)) = _
      rw [hv.1, hv.2, h.symm, h.zero_left, L.rZero_add]
    have o (X V) (hx : IsHoriz S X) (hv : IsVert S V) : g.val X V = L.rZero := by
      rw [gv X V hv, hx.2, v.zero_left]
    have e := tests S g v inv o gh gv
    refine ⟨S, g, ad, inv, ⟨?_, ?_⟩, ?_, ?_, fun X V hx => o X V ((ad.1 X).mpr hx),
      e.1.mpr hi, e.2.mpr hp⟩
    · intro a X Y
      dsimp only [g, orthSum]
      rw [ad.2.1, ad.2.2.1, th.1, tv.1, dist]
    · intro p X Y hx
      obtain ⟨hh, hv⟩ := ad.2.2.2 p X hx
      dsimp only [g, orthSum]
      rw [D.add, th.2 p _ _ hh, tv.2 p _ _ hv, add_zero]
    · intro p X _ hx
      dsimp only [g, orthSum]
      rw [D.add]
      have a := ph p _ ((ad.1 _).mp (hor S X))
      have b := pv p _ (ver S X)
      by_cases hh : D.zeroAt p (S.projH X)
      · rw [th.2 p _ _ hh, zero_add]
        exact b (fun hv => hx ((congrArg (D.zeroAt p) (S.decomp X)).mp (D.vanish p _ _ hh hv)))
      · by_cases hv : D.zeroAt p (S.projV X)
        · rw [tv.2 p _ _ hv, add_zero]
          exact a hh
        · exact add_pos (a hh) (b hv)
    · intro X Y hx hy
      rw [gh X Y ((ad.1 Y).mpr hy), ((ad.1 X).mpr hx).1]
