import OMAStatements.S_mo_260467
import Mathlib

/-!
Clear denominators. The finitely many coefficients `c i` lie in the fraction field of the
polynomial ring, so there is a nonzero polynomial `b` such that every `b * c i` is a polynomial
`a i`. Multiplying the given identity by `b` gives the claim; nothing about the words is used.
-/

theorem OMA.solution : type_of% @OMA.S_mo_260467.main := by
  intro k _ n f _ m w c hc
  obtain ⟨b, hb⟩ := IsLocalization.exist_integer_multiples (nonZeroDivisors (Polynomial k))
    (Finset.univ : Finset (Fin m)) c
  have hb' : ∀ i : Fin m, ∃ x : Polynomial k,
      algebraMap (Polynomial k) (OMA.S_mo_260467.ParameterField k) x =
        (b : Polynomial k) • c i :=
    fun i => RingHom.mem_rangeS.mp (hb i (Finset.mem_univ i))
  choose a ha using hb'
  refine ⟨(b : Polynomial k), nonZeroDivisors.coe_ne_zero b, a, ?_⟩
  have h1 : ∀ i : Fin m,
      OMA.S_mo_260467.coeffMap k n
          (algebraMap (Polynomial k) (OMA.S_mo_260467.ParameterField k) (a i)) *
        OMA.S_mo_260467.wordValue f (w i) =
      OMA.S_mo_260467.coeffMap k n
          (algebraMap (Polynomial k) (OMA.S_mo_260467.ParameterField k) (b : Polynomial k)) *
        (OMA.S_mo_260467.coeffMap k n (c i) * OMA.S_mo_260467.wordValue f (w i)) := by
    intro i
    rw [ha i, Algebra.smul_def, map_mul, mul_assoc]
  rw [Finset.sum_congr rfl (fun i _ => h1 i), ← Finset.mul_sum, hc, mul_one]
