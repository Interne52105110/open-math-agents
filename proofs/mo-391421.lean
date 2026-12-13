import OMAStatements.S_mo_391421
import Mathlib

/-!
Add the fundamental vector of the P connection to the Q tangent vector
before applying the Q connection. This descends through both relations.
Every orbit has a horizontal representative, which forces uniqueness.
-/

open OMA.S_mo_391421 in
theorem OMA.solution : type_of% @OMA.S_mo_391421.main := by
  intro G H P E a b hinv
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro x
    induction x using Quot.inductionOn with
    | _ r => exact congrArg (fun q => Quot.mk (AssocTotalRel P E) (r.1, q)) (E.Q.act_one r.2)
  · intro x h k
    induction x using Quot.inductionOn with
    | _ r => exact congrArg (fun q => Quot.mk (AssocTotalRel P E) (r.1, q)) (E.Q.act_mul r.2 h k)
  · intro x h
    induction x using Quot.inductionOn with
    | _ r => exact congrArg (fun s => Quot.mk (AssocBaseRel P E) (r.1, s)) (E.proj_actH r.2 h)
  have gi (g : G.Carrier) : G.inv (G.inv g) = g := by
    calc
      _ = G.mul (G.inv (G.inv g)) (G.mul (G.inv g) g) := by
        rw [G.mul_left_inv, G.mul_one]
      _ = g := by rw [← G.mul_assoc, G.mul_left_inv, G.one_mul]
  have swap (x y z w : H.Alg) :
      H.algAdd (H.algAdd x y) (H.algAdd z w) =
        H.algAdd (H.algAdd x z) (H.algAdd y w) := by
    rw [H.algAdd_assoc, H.algAdd_assoc, ← H.algAdd_assoc y, H.algAdd_comm y z,
      H.algAdd_assoc z]
  have neg (x y : H.Alg) :
      H.algAdd (H.algNeg x) (H.algNeg y) = H.algNeg (H.algAdd x y) := by
    have hu : H.algAdd (H.algAdd x y) (H.algAdd (H.algNeg x) (H.algNeg y)) = H.algZero := by
      rw [swap, H.algAdd_right_neg, H.algAdd_right_neg, H.algZero_add]
    calc
      _ = H.algAdd H.algZero (H.algAdd (H.algNeg x) (H.algNeg y)) := (H.algZero_add _).symm
      _ = _ := by
        rw [← H.algAdd_right_neg (H.algAdd x y), H.algAdd_comm (H.algAdd x y),
          H.algAdd_assoc, hu, H.algAdd_zero]
  let raw : RawAssocTan P E → H.Alg := fun r =>
    H.algAdd (b.form r.q r.vq) (b.form r.q (E.fundG r.q (a.form r.p r.vp)))
  have desc : ∀ r s, AssocTanRel P E r s → raw r = raw s := by
    intro r s h
    cases h with
    | diag g =>
      dsimp only [raw]
      rw [a.form_equiv, gi, ← E.dActG_fundG, hinv, hinv]
    | orbit t =>
      dsimp only [raw]
      rw [a.form_add, a.form_neg, a.form_fund, E.fundG_add, E.fundG_neg,
        b.form_add, b.form_add, b.form_neg, swap, H.algAdd_right_neg, H.algAdd_zero]
  let f : AssocTan P E → H.Alg := Quot.lift raw desc
  have formula (p q v w) : f (assocTanMk P E p q v w) =
      H.algAdd (b.form q w) (b.form q (E.fundG q (a.form p v))) := rfl
  have horiz (p q v w) (h : a.form p v = G.algZero) :
      f (assocTanMk P E p q v w) = b.form q w := by
    rw [formula, h, E.fundG_zero, b.form_zero, H.algAdd_zero]
  have conn : ∃ c : AssocPrincipalConnection P E, c.form = f := by
    refine ⟨⟨f, ?_, ?_, ?_, ?_, ?_⟩, rfl⟩
    · intro p q
      rw [horiz _ _ _ _ (a.form_zero p), b.form_zero]
    · intro p q v w u t
      rw [formula, formula, formula, a.form_add, E.fundG_add, b.form_add, b.form_add, swap]
    · intro p q v w
      rw [formula, formula, a.form_neg, E.fundG_neg, b.form_neg, b.form_neg, neg]
    · intro x h
      induction x using Quot.inductionOn with
      | _ r =>
        change f (assocTanMk P E r.p (E.Q.act r.q h) r.vp (E.Q.dAct h r.vq)) =
          H.Ad (H.inv h) (f (assocTanMk P E r.p r.q r.vp r.vq))
        rw [formula, formula, ← E.dActH_fundG, b.form_equiv, b.form_equiv, H.ad_add]
    · intro x z
      induction x using Quot.inductionOn with
      | _ r =>
        change f (assocTanMk P E r.1 r.2 (P.space.tZero r.1) (E.Q.fund r.2 z)) = z
        rw [horiz _ _ _ _ (a.form_zero r.1), b.form_fund]
  obtain ⟨c, hc⟩ := conn
  refine ⟨c, by rw [hc]; exact horiz, ?_⟩
  intro d hd
  have he : d.form = c.form := by
    rw [hc]
    funext x
    induction x using Quot.inductionOn with
    | _ r =>
      let t := a.form r.p r.vp
      let v := P.space.tAdd r.vp (P.space.tNeg (P.fund r.p t))
      let w := E.Q.space.tAdd r.vq (E.fundG r.q t)
      have hv : a.form r.p v = G.algZero := by
        dsimp only [v, t]
        rw [a.form_add, a.form_neg, a.form_fund, G.algAdd_right_neg]
      have hx : Quot.mk (AssocTanRel P E) r = assocTanMk P E r.p r.q v w :=
        Quot.sound (AssocTanRel.orbit r t)
      rw [hx, hd _ _ _ _ hv, horiz _ _ _ _ hv]
  cases d with
  | mk df _ _ _ _ _ =>
    cases c with
    | mk cf _ _ _ _ _ =>
      change df = cf at he
      cases he
      rfl
