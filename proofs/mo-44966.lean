import OMAStatements.S_mo_44966
import Mathlib

/-!
Map the equations and action polynomials to the algebraic closure.
Evaluation commutes with this change of coefficients, so the geometric
orbit and stabilizer are exactly those in the given closed-field case.
-/

open OMA.S_mo_44966 in
theorem OMA.solution : type_of% @OMA.S_mo_44966.main := by
  intro H k _ _ n d P f h hc hr x hx ho
  let K := AlgebraicClosure k
  let Q := P.baseChange f
  let i := RingHom.id K
  have ev {ι : Type} (p : MvPolynomial ι k) (v : ι → K) :
      (MvPolynomial.map f p).eval₂ i v = p.eval₂ f v := by
    exact MvPolynomial.eval_map f v p
  have hg : Q.groupPoints i = P.groupPoints f := by
    ext g
    simp [Q, Presentation.groupPoints, Presentation.baseChange, zeros, ev]
    rfl
  have hv : Q.varietyPoints i = P.varietyPoints f := by
    ext y
    simp [Q, Presentation.varietyPoints, Presentation.baseChange, zeros, ev]
    rfl
  have ha : Q.act i = P.act f := by
    funext g y j
    exact ev _ _
  have hq : Q.IsAction i := by
    constructor
    · rw [hg]
      exact h.one_mem
    · rw [hg]
      exact h.mul_mem
    · rw [hg]
      exact h.inv_mem
    · rw [hg, hv, ha]
      exact h.act_mem
    · rw [hv, ha]
      exact h.one_act
    · rw [hg, hv, ha]
      exact h.mul_act
  have hy : f ∘ x ∈ Q.varietyPoints i := by
    rw [hv]
    intro p hp
    change p.eval₂ f (f ∘ x) = 0
    have compat (q : MvPolynomial (Fin d) k) :
        q.eval₂ f (f ∘ x) = f (MvPolynomial.eval x q) := by
      induction q using MvPolynomial.induction_on with
      | C a => simp
      | add a b ha' hb' => simp [MvPolynomial.eval₂_add, ha', hb']
      | mul_X a j ha' => simp [MvPolynomial.eval₂_mul, ha']
    rw [compat, show MvPolynomial.eval x p = 0 from hx p hp, map_zero]
  have ht := H K n d Q hq (hg.symm ▸ hc) (hg.symm ▸ hr) (f ∘ x) hy
  change zariskiClosed id (Q.orbit i (f ∘ x)) → reductive (Q.stabilizer i (f ∘ x)) at ht
  unfold Presentation.orbit Presentation.stabilizer at ht
  rw [hg, ha] at ht
  exact ht ho
