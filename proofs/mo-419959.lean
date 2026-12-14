import OMAStatements.S_mo_419959
import Mathlib

/-!
Reversal exchanges the generators, while inversion reverses their order.
Use the two integral shears and expand the determinant under change of basis.
-/

open OMA.S_mo_419959 in
theorem OMA.solution : type_of% @OMA.S_mo_419959.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro G C M
    have rev (g : G) (h : InPosMonoid M g) : InNegMonoid M (M.revConj g) := by
      induction h with
      | one => rw [M.revConj_one]; exact .one
      | twist_mul c _ ih =>
        rw [M.revConj_mul, M.revConj_twist]
        exact .negTwist_mul _ ih
    have back (g : G) (h : InNegMonoid M g) : InPosMonoid M (M.revConj g) := by
      induction h with
      | one => rw [M.revConj_one]; exact .one
      | negTwist_mul c _ ih =>
        have e := M.revConj_twist (M.revCurve c)
        rw [M.revCurve_invol] at e
        rw [M.revConj_mul, ← e, M.revConj_invol]
        exact .twist_mul _ ih
    refine ⟨⟨fun x => ⟨_, rev _ x.2⟩, fun x => ⟨_, back _ x.2⟩,
      fun x => Subtype.ext (M.revConj_invol x.val),
      fun x => Subtype.ext (M.revConj_invol x.val), M.revConj_one,
      fun x y _ => M.revConj_mul x.val y.val⟩, ?_⟩
    have left (a : G) : M.mul (M.inv a) a = M.one := by
      calc
        _ = M.mul (M.mul (M.inv a) a) (M.mul (M.inv a) (M.inv (M.inv a))) := by
          rw [M.mul_inv_cancel, M.mul_one]
        _ = _ := by
          rw [M.mul_assoc, ← M.mul_assoc a, M.mul_inv_cancel, M.one_mul, M.mul_inv_cancel]
    have uniq (a b : G) (h : M.mul a b = M.one) : M.inv a = b := by
      calc
        _ = M.mul (M.inv a) (M.mul a b) := by rw [h, M.mul_one]
        _ = _ := by rw [← M.mul_assoc, left, M.one_mul]
    have inv (a b : G) : M.inv (M.mul a b) = M.mul (M.inv b) (M.inv a) := by
      apply uniq
      rw [M.mul_assoc, ← M.mul_assoc b, M.mul_inv_cancel, M.one_mul, M.mul_inv_cancel]
    have e := uniq M.one M.one (M.one_mul _)
    have pos (x y : G) (hx : InPosMonoid M x) (hy : InPosMonoid M y) :
        InPosMonoid M (M.mul x y) := by
      induction hx with
      | one => rwa [M.one_mul]
      | twist_mul c _ ih => rw [M.mul_assoc]; exact .twist_mul c ih
    have neg (x y : G) (hx : InNegMonoid M x) (hy : InNegMonoid M y) :
        InNegMonoid M (M.mul x y) := by
      induction hx with
      | one => rwa [M.one_mul]
      | negTwist_mul c _ ih => rw [M.mul_assoc]; exact .negTwist_mul c ih
    have aux (x : G) (hx : InNegMonoid M x) : InPosMonoid M (M.inv x) := by
      induction hx with
      | one => rw [e]; exact .one
      | negTwist_mul c _ ih =>
        rw [inv, uniq _ _ (left _)]
        apply pos _ _ ih
        simpa only [M.mul_one] using (InPosMonoid.twist_mul (M := M) c .one)
    intro x
    constructor
    · intro hx
      induction hx with
      | one => rw [e]; exact .one
      | twist_mul c _ ih =>
        rw [inv]
        apply neg _ _ ih
        simpa only [M.mul_one] using (InNegMonoid.negTwist_mul (M := M) c .one)
    · intro hx
      simpa only [uniq _ _ (left x)] using aux _ hx
  · let mul : SL2Z → SL2Z → SL2Z := fun a b => ⟨mat2Mul a.val b.val, by
      rw [show mat2Det (mat2Mul a.val b.val) = mat2Det a.val * mat2Det b.val by
        simp only [mat2Det,mat2Mul]; ring, a.property, b.property, one_mul]⟩
    let one : SL2Z := ⟨⟨1,0,0,1⟩, rfl⟩
    let inv : SL2Z → SL2Z := fun a =>
      ⟨⟨a.val.a22,-a.val.a12,-a.val.a21,a.val.a11⟩, by
        refine Eq.trans ?_ a.property
        simp [mat2Det, mul_comm]⟩
    let rev : SL2Z → SL2Z := fun a =>
      ⟨⟨a.val.a11,-a.val.a12,-a.val.a21,a.val.a22⟩, by
        refine Eq.trans ?_ a.property
        simp [mat2Det]⟩
    have ext (a b : Mat2Z) (h : a.a11 = b.a11) (i : a.a12 = b.a12)
        (j : a.a21 = b.a21) (k : a.a22 = b.a22) : a = b := by
      cases a; cases b; simp only at h i j k; subst_vars; rfl
    let M : MCGWithTwists SL2Z Bool := {
      mul := mul
      one := one
      inv := inv
      mul_assoc := by
        intros
        apply Subtype.ext
        apply ext <;> dsimp [mul,mat2Mul] <;> ring
      one_mul := by intro a; apply Subtype.ext; apply ext <;> simp [mul,one,mat2Mul]
      mul_one := by intro a; apply Subtype.ext; apply ext <;> simp [mul,one,mat2Mul]
      mul_inv_cancel := by
        intro a
        have h := a.property
        unfold mat2Det at h
        apply Subtype.ext
        apply ext <;> dsimp [mul,one,inv,mat2Mul]
        · linear_combination h
        · ring
        · ring
        · linear_combination h
      twist := fun b => if b then sl2TwistA else sl2TwistB
      revCurve := id
      revConj := rev
      revConj_one := rfl
      revConj_mul := by
        intros
        apply Subtype.ext
        apply ext <;> dsimp [mul,mat2Mul,rev] <;> ring
      revConj_invol := by intro a; apply Subtype.ext; apply ext <;> simp [rev]
      revConj_twist := by intro b; cases b <;> rfl
      revCurve_invol := fun _ => rfl }
    refine ⟨M, rfl, rfl, rfl, rfl, ?_⟩
    intro a
    change (rev a).val = _
    apply ext <;> simp [rev, mat2Mul, mat2Refl]
  · intro c P hc hp u v w
    refine ⟨?_, by omega⟩
    have h : det3 (apply3 P u) (apply3 P v) (apply3 P w) = mat3Det P * det3 u v w := by
      simp only [mat3Det,det3,apply3]
      ring
    unfold contactFormEval
    rw [h, hp]
    ring
