import OMAStatements.S_mo_444166
import Mathlib

/-!
Expand scalar multiplication by one plus one to commute sums. Lift each slice
back to a pure tensor and use uniqueness on generators. For the integer example
use the second factor as the tensor product.
-/

open OMA.S_mo_444166 in
theorem OMA.solution : type_of% @OMA.S_mo_444166.main := by
  have cancel {R} (M : ModData R) (x y z : M.Carrier)
      (h : M.add x z = M.add y z) : x = y := by
    have e := congrArg (fun t => M.add t (M.neg z)) h
    simpa only [M.add_assoc, M.add_neg, M.add_zero] using e
  have inv {R} (M : ModData R) (x) : M.add (M.neg x) x = M.zero := by
    apply cancel M _ _ (M.neg x)
    rw [M.add_assoc, M.add_neg, M.add_zero, M.zero_add]
  have swap {R} (M : ModData R) (x y z w) :
      M.add (M.add x y) (M.add z w) = M.add (M.add x z) (M.add y w) := by
    have e := M.smul_add (R.add R.one R.one) y z
    simp only [M.add_smul, M.one_smul] at e
    rw [← M.add_assoc, ← M.add_assoc] at e
    have k := congrArg (M.add (M.neg y)) (cancel M _ _ z e)
    simp only [M.add_assoc] at k
    rw [← M.add_assoc (M.neg y) y, inv, M.zero_add,
        ← M.add_assoc (M.neg y) y, inv, M.zero_add] at k
    rw [M.add_assoc, M.add_assoc x z, ← M.add_assoc y, ← k, M.add_assoc]
  have mapSum {R} {M N : ModData R} (f : ModHom M N) {n} (g : Fin n → M.Carrier) :
      f.toFun (finSum M g) = finSum N (fun i => f.toFun (g i)) := by
    induction n with
    | zero => exact f.map_zero
    | succ n ih => rw [finSum, f.map_add, ih]; rfl
  have sumHom {R} {M N : ModData R} {n} (f : Fin n → ModHom M N) :
      ∃ F : ModHom M N, ∀ x, F.toFun x = finSum N (fun i => (f i).toFun x) := by
    induction n with
    | zero =>
      exact ⟨⟨fun _ => N.zero, rfl, fun _ _ => (N.zero_add _).symm,
        fun r _ => (N.smul_zero r).symm⟩, fun _ => rfl⟩
    | succ n ih =>
      obtain ⟨F,h⟩ := ih (fun i => f i.castSucc)
      let G := f (Fin.last n)
      refine ⟨⟨fun x => N.add (F.toFun x) (G.toFun x), ?_, ?_, ?_⟩, ?_⟩
      · rw [F.map_zero, G.map_zero, N.zero_add]
      · intro x y
        rw [F.map_add, G.map_add, swap]
      · intro r x
        rw [F.map_smul, G.map_smul, N.smul_add]
      · intro x
        dsimp only
        rw [h]
        rfl
  have comp {R} {M N P : ModData R} (f : ModHom N P) (g : ModHom M N) :
      ∃ F : ModHom M P, ∀ x, F.toFun x = f.toFun (g.toFun x) :=
    ⟨⟨fun x => f.toFun (g.toFun x), (congrArg f.toFun g.map_zero).trans f.map_zero,
      fun x y => (congrArg f.toFun (g.map_add x y)).trans (f.map_add _ _),
      fun r x => (congrArg f.toFun (g.map_smul r x)).trans (f.map_smul _ _)⟩, fun _ => rfl⟩
  have left {R} {X Y Z : ModData R} (T : TensorProd X Y) (b : BilinMap X Y Z)
      (F : ModHom Z T.toMod) (h : ∀ x y, F.toFun (b.toFun x y) = T.tmul.toFun x y) :
      ∀ t, F.toFun ((kunnethMap T b).toFun t) = t := by
    obtain ⟨G,hG⟩ := comp F (T.lift Z b)
    intro t
    rw [kunnethMap, ← hG]
    exact T.lift_unique _ G ⟨id,rfl,fun _ _ => rfl,fun _ _ => rfl⟩
      (fun x y => by rw [hG,T.lift_tmul,h]; rfl) t
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro R X Y Z T D
    let l (x : X.Carrier) : ModHom Y T.toMod :=
      ⟨T.tmul.toFun x, T.tmul.map_zero_right x, T.tmul.map_add_right x,
       fun r => T.tmul.map_smul_right r x⟩
    let r (y : Y.Carrier) : ModHom X T.toMod :=
      ⟨fun x => T.tmul.toFun x y, T.tmul.map_zero_left y,
       fun a b => T.tmul.map_add_left a b y, fun a b => T.tmul.map_smul_left a b y⟩
    choose f hf using fun i => comp (l (D.diagLeft i)) (D.pushSlice i)
    obtain ⟨F,hF⟩ := sumHom f
    refine ⟨F, left T _ F ?_, ?_⟩
    · intro x y
      simp only [hF, hf, D.proj_formula]
      have k := mapSum (r y) (fun i => X.smul (D.eulerSlice i x) (D.diagLeft i))
      rw [D.diag_repro_X] at k
      simpa only [l,r,T.tmul.map_smul_left,T.tmul.map_smul_right] using k.symm
    · intro z
      rw [hF, mapSum]
      simp only [hf,l,kunnethMap,T.lift_tmul,D.diag_repro_XY]
  · intro R X Y Z T D
    let l (x : X.Carrier) : ModHom Y T.toMod :=
      ⟨T.tmul.toFun x, T.tmul.map_zero_right x, T.tmul.map_add_right x,
       fun r => T.tmul.map_smul_right r x⟩
    let r (y : Y.Carrier) : ModHom X T.toMod :=
      ⟨fun x => T.tmul.toFun x y, T.tmul.map_zero_left y,
       fun a b => T.tmul.map_add_left a b y, fun a b => T.tmul.map_smul_left a b y⟩
    choose f hf using fun i => comp (r (D.basisY i)) (D.pushFirst i)
    obtain ⟨F,hF⟩ := sumHom f
    have H := left T D.extProd F (by
      intro x y
      simp only [hF, hf, D.proj_formula]
      have k := mapSum (l x) (fun i => Y.smul (D.eulerY i y) (D.basisY i))
      rw [D.dual_basis_Y] at k
      simpa only [l,r,T.tmul.map_smul_left,T.tmul.map_smul_right] using k.symm)
    exact ⟨F,H,fun a b e => (H a).symm.trans ((congrArg F.toFun e).trans (H b))⟩
  · let t : BilinMap intMod intPairMod intPairMod :=
      ⟨intPairMod.smul, fun y => Prod.ext (zero_mul y.1) (zero_mul y.2),
       intPairMod.add_smul, intPairMod.mul_smul, intPairMod.smul_zero,
       intPairMod.smul_add, fun r n y => Prod.ext (Int.mul_left_comm (n : ℤ) (r : ℤ) y.1) (Int.mul_left_comm (n : ℤ) (r : ℤ) y.2)⟩
    have one (y) : t.toFun (1 : ℤ) y = y := intPairMod.one_smul y
    let T : TensorProd intMod intPairMod := {
      toMod := intPairMod
      tmul := t
      lift := fun _ b => ⟨b.toFun (1 : ℤ), b.map_zero_right _, b.map_add_right _,
        fun r => b.map_smul_right r _⟩
      lift_tmul := by
        intro P b x y
        change b.toFun (1 : ℤ) (intPairMod.smul x y) = _
        exact (b.map_smul_right x (1 : ℤ) y).trans
          ((b.map_smul_left x (1 : ℤ) y).symm.trans
            (congrArg (fun z : ℤ => b.toFun z y) (Int.mul_one x)))
      lift_unique := by
        intro P f g h y
        simpa only [one] using h (1 : ℤ) y }
    have e (y : ℤ × ℤ) : (kunnethMap T bassExtProd).toFun y = (y.1,y.2,(0 : ℤ)) :=
      Prod.ext (Int.one_mul _) (Prod.ext (Int.one_mul _) rfl)
    refine ⟨T, ?_, ((0 : ℤ),(0 : ℤ),(1 : ℤ)), ?_⟩
    · intro a b h
      change (kunnethMap T bassExtProd).toFun (a : ℤ × ℤ) = (kunnethMap T bassExtProd).toFun (b : ℤ × ℤ) at h
      rw [e a,e b] at h
      exact Prod.ext (congrArg (fun v : ℤ × ℤ × ℤ => v.1) h)
        (congrArg (fun v : ℤ × ℤ × ℤ => v.2.1) h)
    · intro a h
      rw [e a] at h
      exact (show (0 : ℤ) ≠ 1 by decide) (congrArg (fun v : ℤ × ℤ × ℤ => v.2.2) h)
  · intro R X Y Z T b F h
    let G := kunnethMap T b
    change (∀ z, ∃ t, G.toFun t = z) ↔ _
    constructor
    · intro sur z hz
      obtain ⟨t,rfl⟩ := sur z
      rw [show t = T.toMod.zero from (h t).symm.trans hz, G.map_zero]
    · intro ker z
      refine ⟨F.toFun z, ?_⟩
      let a := G.toFun (F.toFun z)
      have k : F.toFun a = F.toFun z := h _
      have u := F.map_add a (Z.neg a)
      rw [Z.add_neg,F.map_zero,k] at u
      have v := ker (Z.add z (Z.neg a)) ((F.map_add _ _).trans u.symm)
      exact cancel Z a z (Z.neg a) ((Z.add_neg a).trans v.symm)
