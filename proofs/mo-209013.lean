import OMAStatements.S_mo_209013
import Mathlib

/-!
A positive-degree homogeneous polynomial has zero constant term.
The vanishing hypothesis forces every coordinate except the last to vanish.
-/

open OMA.S_mo_209013 in
theorem OMA.solution : type_of% @OMA.S_mo_209013.main := by
  intro k _ n d hd f hf hz p
  have he : MvPolynomial.eval (0 : Fin n → k) f = 0 := by
    rw [MvPolynomial.eval_zero]
    change MvPolynomial.coeff 0 f = 0
    by_contra hn
    have h := hf.degree_eq_sum_deg_support (MvPolynomial.mem_support_iff.mpr hn)
    simp at h
    omega
  unfold coneVertexPt
  conv_rhs => lhs; rw [← p.mk_rep]
  rw [Projectivization.mk_eq_mk_iff']
  constructor
  · intro h
    have e := hz _ h
    refine ⟨p.rep (Fin.last n), ?_⟩
    funext i
    cases i using Fin.lastCases with
    | last => simp [coneVertex]
    | cast j =>
      have hj : p.rep j.castSucc = 0 := congrFun e j
      simp [coneVertex, hj]
  · rintro ⟨a, ha⟩
    rw [← ha]
    have h : (a • coneVertex k n) ∘ Fin.castSucc = 0 := by
      funext i
      simp [coneVertex]
    rw [h]
    exact he
