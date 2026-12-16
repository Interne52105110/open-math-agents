import OMAStatements.S_mo_67512
import Mathlib

/-!
On y² = x³ + x, negation fixes exactly the points with y = 0 and infinity.
The cubic has one real root and three complex roots. Two distinct nonzero
complex points of order two generate the four-element torsion subgroup.
-/

open OMA.S_mo_67512 in
theorem OMA.solution : type_of% @OMA.S_mo_67512.main := by
  classical
  let W := fun (K : Type) [Field K] => (⟨0,0,0,1,0⟩ : WeierstrassCurve K)
  have ell (K : Type) [Field K] [CharZero K] : (W K).IsElliptic := by
    constructor
    norm_num [W, WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
      WeierstrassCurve.b₆, WeierstrassCurve.b₈, isUnit_iff_ne_zero]
  have ns (K : Type) [Field K] [CharZero K] (x : K) (h : x ^ 3 + x = 0) :
      (W K).toAffine.Nonsingular x 0 := by
    have := ell K
    apply WeierstrassCurve.Affine.equation_iff_nonsingular.mp
    rw [WeierstrassCurve.Affine.equation_iff]
    simpa [W,WeierstrassCurve.toAffine] using h.symm
  let pt (K : Type) [Field K] [CharZero K] [DecidableEq K] (x : K) (h : x ^ 3 + x = 0) :
      twoTorsion (W K) :=
    ⟨.some x 0 (ns K x h), by
      change 2 • WeierstrassCurve.Affine.Point.some x 0 (ns K x h) = 0
      rw [two_smul]
      apply WeierstrassCurve.Affine.Point.add_self_of_Y_eq
      simp [WeierstrassCurve.Affine.negY,W]⟩
  have cover (K : Type) [Field K] [CharZero K] [DecidableEq K] (P : twoTorsion (W K)) :
      P = 0 ∨ ∃ x h, P = pt K x h := by
    rcases P with ⟨p,hp⟩
    change 2 • p = 0 at hp
    rw [two_smul] at hp
    cases p with
    | zero => exact Or.inl rfl
    | some x y h =>
      have hy : y = (W K).toAffine.negY x y := by
        by_contra e
        rw [WeierstrassCurve.Affine.Point.add_self_of_Y_ne e] at hp
        cases hp
      change y = -y - 0 * x - 0 at hy
      have hy0 : y = 0 := by linear_combination hy / 2
      subst y
      have hx := (WeierstrassCurve.Affine.equation_iff ..).mp h.1
      have hh : x ^ 3 + x = 0 := by simpa [W,WeierstrassCurve.toAffine] using hx.symm
      exact Or.inr ⟨x,hh,rfl⟩
  have ne (K : Type) [Field K] [CharZero K] [DecidableEq K] (x : K) (h : x ^ 3 + x = 0) :
      (pt K x h).val ≠ 0 := by intro e; cases e
  refine ⟨W ℝ,ell ℝ, ?_, ?_, inferInstance,
    ⟨Algebra.FormallyEtale.of_isSeparable ℝ ℂ,
      Algebra.FinitePresentation.of_finiteType.mp inferInstance⟩, ?_⟩
  · exact ⟨(pt ℝ 0 (by simp)).val, addOrderOf_eq_prime (pt ℝ 0 (by simp)).property
      (ne ℝ 0 (by simp))⟩
  · rintro ⟨e⟩
    have only (P : twoTorsion (W ℝ)) (h : P ≠ 0) : P = pt ℝ 0 (by simp) := by
      obtain ⟨x,hx,rfl⟩ := (cover ℝ P).resolve_left h
      have hz : x * (x^2 + 1) = 0 := by linear_combination hx
      have eq := (mul_eq_zero.mp hz).resolve_right (by positivity)
      subst x
      rfl
    have h := only (e (0,1)) (fun he => (by decide : ((0,1) : ZMod 2 × ZMod 2) ≠ 0)
      (e.injective (he.trans (map_zero e).symm)))
    have k := only (e (1,0)) (fun he => (by decide : ((1,0) : ZMod 2 × ZMod 2) ≠ 0)
      (e.injective (he.trans (map_zero e).symm)))
    exact (by decide : ((0,1) : ZMod 2 × ZMod 2) ≠ (1,0)) (e.injective (h.trans k.symm))
  · have bc : (W ℝ).baseChange ℂ = W ℂ := by
      simp [W,WeierstrassCurve.baseChange,WeierstrassCurve.map]
    rw [bc]
    let A := pt ℂ 0 (by simp)
    let B := pt ℂ Complex.I (by rw [pow_succ,Complex.I_sq]; ring)
    let C := pt ℂ (-Complex.I) (by rw [pow_succ,neg_sq,Complex.I_sq]; ring)
    have ha : A ≠ 0 := fun h => ne ℂ 0 (by simp) (congrArg Subtype.val h)
    have hb : B ≠ 0 := fun h => ne ℂ Complex.I (by rw [pow_succ,Complex.I_sq]; ring) (congrArg Subtype.val h)
    have ab : A ≠ B := by
      intro h
      exact Complex.I_ne_zero (WeierstrassCurve.Affine.Point.some.inj
        (congrArg Subtype.val h)).1.symm
    have all (P : twoTorsion (W ℂ)) : P = 0 ∨ P = A ∨ P = B ∨ P = C := by
      rcases cover ℂ P with h | ⟨x,h,rfl⟩
      · exact Or.inl h
      have fact : x * (x - Complex.I) * (x + Complex.I) = 0 := by
        linear_combination h - x * Complex.I_sq
      rw [mul_eq_zero,mul_eq_zero,sub_eq_zero,add_eq_zero_iff_eq_neg] at fact
      rcases fact with (rfl|rfl)|rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr (Or.inl rfl))
      · exact Or.inr (Or.inr (Or.inr rfl))
    have dbl (P : twoTorsion (W ℂ)) : P + P = 0 := by
      apply Subtype.ext
      exact (two_smul ℕ P.val).symm.trans P.property
    have sum : A + B = C := by
      rcases all (A+B) with h|h|h|h
      · exact (ab (add_right_cancel (h.trans (dbl B).symm))).elim
      · exact (hb (add_left_cancel (h.trans (add_zero A).symm))).elim
      · exact (ha (add_right_cancel (h.trans (zero_add B).symm))).elim
      exact h
    let f (P : twoTorsion (W ℂ)) : ZMod 2 →+ twoTorsion (W ℂ) :=
      { toFun := fun i => if i = 0 then 0 else P
        map_zero' := if_pos rfl
        map_add' := by
          intro i j
          have cases2 : ∀ i : ZMod 2, i = 0 ∨ i = 1 := by decide
          have e : (1 : ZMod 2) + 1 = 0 := by decide
          rcases cases2 i with rfl|rfl <;> rcases cases2 j with rfl|rfl <;> simp [e,dbl] }
    let g : ZMod 2 × ZMod 2 →+ twoTorsion (W ℂ) :=
      (f A).comp (AddMonoidHom.fst _ _) + (f B).comp (AddMonoidHom.snd _ _)
    have ga : g (1,0) = A := by simp [g,f]
    have gb : g (0,1) = B := by simp [g,f]
    have gc : g (1,1) = C := by simp [g,f,sum]
    refine ⟨AddEquiv.ofBijective g ⟨?_,?_⟩⟩
    · apply (injective_iff_map_eq_zero g).mpr
      rintro ⟨i,j⟩ h
      have cases2 : ∀ i : ZMod 2, i = 0 ∨ i = 1 := by decide
      rcases cases2 i with rfl|rfl <;> rcases cases2 j with rfl|rfl
      · rfl
      · exact (hb (gb.symm.trans h)).elim
      · exact (ha (ga.symm.trans h)).elim
      · exact (ab (add_right_cancel (sum.trans (gc.symm.trans (h.trans (dbl B).symm))))).elim
    · intro P
      rcases all P with rfl|rfl|rfl|rfl
      · exact ⟨0,map_zero g⟩
      · exact ⟨(1,0),ga⟩
      · exact ⟨(0,1),gb⟩
      · exact ⟨(1,1),gc⟩
