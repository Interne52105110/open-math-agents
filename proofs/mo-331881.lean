import OMAStatements.S_mo_331881
import Mathlib

/-!
Use skew symmetry for linearity in the first slot. After expanding the differential only Jacobi remains.
-/

open OMA.S_mo_331881 in
theorem OMA.solution : type_of% @OMA.S_mo_331881.main := by
  intro A L _ _ _ a b _ hs hp hm hz hn hb ha hj w f
  have skew (v u : L) : d1 a b w v u = -d1 a b w u v := by
    unfold d1
    rw [hn v u, map_neg]
    abel
  have right (g : A) (v u : L) : d1 a b w v (g • u) = g * d1 a b w v u := by
    simp only [d1, hb, map_add, map_smul, smul_eq_mul, hp, hm]
    ring
  refine ⟨?_, skew, right, ?_, ?_, ?_⟩
  · intro v
    simp [d1, hz]
  · intro g v u
    rw [skew, right, skew u v, mul_neg, neg_neg]
  · intro v u
    rw [ha, sub_self]
  · intro u v t
    have j := congrArg w (hj u v t)
    rw [hn u (b v t), hn v (b t u), hn t (b u v)] at j
    have e : b (b t u) v = -b (b u t) v := by
      rw [hn (b t u) v, hn t u]
      have h : b v (-(b u t)) = -b v (b u t) := by
        have h1 : a v 1 = 0 := by
          have h' := hp v 1 1
          simpa using h'
        have h0 : a v 0 = 0 := by simpa using hs v 1 1
        have hn1 : a v (-1) = 0 := by simpa [h0, h1] using hs v 0 1
        simpa [hn1] using hb v (-1) (b u t)
      rw [h, hn v (b u t), neg_neg]
    rw [e] at j
    simp only [map_add, map_neg, map_zero] at j
    simp only [d2, d1, hs, ha]
    linear_combination -j
