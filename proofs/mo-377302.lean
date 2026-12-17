import OMAStatements.S_mo_377302
import Mathlib

/-!
Fix the leading and constant coefficients, then solve at one. The residue sum gives the remaining evaluation.
-/

open OMA.S_mo_377302 in
theorem OMA.solution : type_of% @OMA.S_mo_377302.main := by
  have H : ∀ u v w t : ℂ, u + v + w + t = 0 → Function.Bijective (forget u v w t) := by
    intro u v w t hs
    constructor
    · rintro ⟨⟨x, ⟨a,b,c⟩⟩, h⟩ ⟨⟨y, ⟨d,e,f⟩⟩, k⟩ he
      change x = y at he
      subst y
      simp only [HasResidues, eval, one_pow, mul_one] at h k
      obtain ⟨ha,hc,hb,_⟩ := h
      obtain ⟨hd,hf,he,_⟩ := k
      have ad : a = d := neg_injective (ha.trans hd.symm)
      have cf := hc.trans hf.symm
      have be : b = e := by linear_combination hb - he - ad - cf
      apply Subtype.ext
      simp only [ad, be, cf]
    · intro x
      refine ⟨⟨(x, ⟨-u, w * (1 - x.val) + u - v * x.val, v * x.val⟩), ?_⟩, rfl⟩
      simp only [HasResidues, eval, neg_neg]
      exact ⟨trivial, trivial, by ring, by linear_combination (x.val - x.val ^ 2) * hs⟩
  have P := H 3 (-1) (-1) (-1) (by norm_num)
  have Q := H 1 1 (-1) (-1) (by norm_num)
  refine ⟨H, P, Q, ?_⟩
  intro x
  obtain ⟨⟨⟨y,p⟩, hp⟩, ey⟩ := P.2 x
  obtain ⟨⟨⟨z,q⟩, hq⟩, ez⟩ := Q.2 x
  change y = x at ey
  change z = x at ez
  subst y
  subst z
  refine ⟨p,q,hp,hq,?_⟩
  intro h
  subst q
  have bad : (3 : ℂ) = 1 := hp.1.symm.trans hq.1
  norm_num at bad
