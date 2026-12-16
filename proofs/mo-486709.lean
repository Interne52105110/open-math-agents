import OMAStatements.S_mo_486709
import Mathlib

/-!
Use the minors for independence and orthogonality. Evaluate Jacobi on basis vectors and test graph closure on two generators. The explicit connection yields the curvature identity.
-/

set_option maxHeartbeats 2000000 in
open OMA.S_mo_486709 in
theorem OMA.solution : type_of% @OMA.S_mo_486709.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro K _ _ _
    constructor
    · unfold isLieAlgebra isBilinearOp isLinearMap
      refine ⟨⟨fun _ => ⟨?_, ?_⟩, fun _ => ⟨?_, ?_⟩⟩, ?_, ?_⟩ <;>
        intros <;> funext i <;> fin_cases i <;> norm_num [cross3] <;> ring1
    intro u v h
    have hc : cross3 u v ≠ 0 := by
      intro he
      have h0 := congrFun he 0
      have h1 := congrFun he 1
      have h2 := congrFun he 2
      norm_num [cross3] at h0 h1 h2
      have hv : v = 0 := by
        funext i
        exact (h (v i) (-u i) (by
          funext j
          fin_cases i <;> fin_cases j <;> norm_num <;> grind)).1
      exact one_ne_zero (h 0 1 (by simp [hv])).2
    refine ⟨hc, ?_⟩
    intro a b c e
    have ht := congrArg (fun z => dot z (cross3 u v)) e
    have hh : c * (cross3 u v 0 ^ 2 + cross3 u v 1 ^ 2 + cross3 u v 2 ^ 2) = 0 := by
      norm_num [dot,Fin.sum_univ_succ,cross3] at ht
      norm_num [cross3, -mul_eq_zero]
      linear_combination ht
    have hz : c = 0 := by
      by_contra hn
      have hs := (mul_eq_zero.mp hh).resolve_left hn
      apply hc
      rw [add_eq_zero_iff_of_nonneg (by positivity) (sq_nonneg _),
        add_eq_zero_iff_of_nonneg (sq_nonneg _) (sq_nonneg _)] at hs
      simp only [sq_eq_zero_iff] at hs
      funext i
      fin_cases i
      · exact hs.1.1
      · exact hs.1.2
      · exact hs.2
    simp [hz] at e
    exact ⟨(h a b e).1,(h a b e).2,hz⟩
  · intro K _ _ _ a b c t
    refine ⟨?_, ?_, ?_, ?_⟩
    · funext i; fin_cases i <;> simp +decide [iso4Bracket,stdBasis]
    · funext i; fin_cases i <;> simp +decide [iso4Bracket,stdBasis]
    · funext i; fin_cases i <;> simp +decide [iso4Bracket,stdBasis]
    constructor
    · intro h
      have e := h.2.2 (stdBasis 1) (stdBasis 2) (stdBasis 3)
      have s := congrFun e 0
      have r := congrFun e 3
      simp +decide [iso4Bracket,stdBasis] at s r
      exact ⟨mul_eq_zero.mpr s.symm, mul_eq_zero.mpr r.symm⟩
    · rintro ⟨h,g⟩
      unfold isLieAlgebra isBilinearOp isLinearMap
      refine ⟨⟨fun _ => ⟨?_, ?_⟩, fun _ => ⟨?_, ?_⟩⟩, ?_, ?_⟩
      all_goals
        intros
        funext i
        fin_cases i <;> simp +decide [iso4Bracket] <;> ring_nf
      all_goals
        rcases mul_eq_zero.mp h with ha | hc
        · rw [ha]; ring
        · rcases mul_eq_zero.mp g with ha | ht
          · rw [ha]; ring
          · subst c t; ring
  · intro K _ _ _ a b c t h
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · rintro hc rfl l H
      have e := H ![l 0,1,0,0] ![l 1,0,1,0]
        (by simp [inGraphSubspace]) (by simp [inGraphSubspace])
      simp +decide [inGraphSubspace,iso4Bracket] at e
      nlinarith [sq_nonneg (l 0), sq_nonneg (l 1)]
    · rintro r hr rfl rfl
      have ha := (mul_eq_zero.mp h).resolve_right (mul_ne_zero hr hr)
      subst a
      refine ⟨?_, ?_, ?_⟩
      · intro X
        funext i
        fin_cases i <;> simp +decide [iso4ToSO3Add,so3AddToIso4,hr]
      · rintro ⟨X,y⟩
        apply Prod.ext
        · funext i
          fin_cases i <;> simp +decide [iso4ToSO3Add,so3AddToIso4,hr]
        · rfl
      · intro X Y
        apply Prod.ext
        · funext i
          fin_cases i <;> simp +decide [iso4ToSO3Add,iso4Bracket,cross3] <;> ring1
        · simp [iso4ToSO3Add,iso4Bracket]
    · rintro rfl
      exact ⟨0,fun X Y _ _ => by simp [inGraphSubspace,iso4Bracket]⟩
    · intro ht
      refine ⟨![0,0,c/t],fun X Y _ _ => ?_⟩
      simp +decide [inGraphSubspace,iso4Bracket]
      field_simp
    · rintro r rfl rfl
      refine ⟨![r,0,-b],fun X Y hx hy => ?_⟩
      simp +decide [inGraphSubspace,iso4Bracket] at hx hy ⊢
      rw [hx,hy]
      rcases mul_eq_zero.mp h with ha | hr
      · rw [ha]; ring
      · have : r = 0 := by simpa using hr
        rw [this]; ring
  · intro K _ _ _ a
    constructor
    · unfold isLieAlgebra isBilinearOp isLinearMap
      refine ⟨⟨fun _ => ⟨?_, ?_⟩, fun _ => ⟨?_, ?_⟩⟩, ?_, ?_⟩ <;>
        intros <;> funext i <;> fin_cases i <;> norm_num [bianchiVBracket] <;> ring1
    intro X Y
    have lc (U V : Fin 3 → K) : leviCivita3 (bianchiVBracket a) U V =
        ![a*(U 1*V 1+U 2*V 2),-a*U 1*V 0,-a*U 2*V 0] := by
      funext i
      fin_cases i <;> simp +decide [leviCivita3,dot,Fin.sum_univ_succ,bianchiVBracket,stdBasis] <;> ring1
    have eq : dot (riemannCurv3 (bianchiVBracket a) X Y Y) X =
        -(a*a)*(dot X X * dot Y Y - dot X Y * dot X Y) := by
      simp only [riemannCurv3,lc]
      have third (x y z : K) : ![x,y,z] 2 = z := rfl
      norm_num [dot,Fin.sum_univ_succ,bianchiVBracket,third]
      ring
    refine ⟨eq, ?_⟩
    rw [eq]
    apply mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (mul_self_nonneg _))
    simp [dot,Fin.sum_univ_succ]
    nlinarith only [sq_nonneg (X 0*Y 1-X 1*Y 0),sq_nonneg (X 0*Y 2-X 2*Y 0),
      sq_nonneg (X 1*Y 2-X 2*Y 1)]
