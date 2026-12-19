import OMAStatements.S_mo_184648
import Mathlib

/-!
Common residues characterize the lattice, with unique Euclidean quotients.
A nonzero common product forces all four factors to be one and contradicts the fifth power condition.
-/

open OMA.S_mo_184648 in
theorem OMA.solution : type_of% @OMA.S_mo_184648.main := by
  constructor
  · intro a b c d
    constructor
    · rintro ⟨i,j,k,l,h⟩
      dsimp only at h
      refine ⟨a%5,a/5,b/5,c/5,d/5,?_,?_⟩
      · unfold normal
        omega
      · unfold normal
        intros
        omega
    · rintro ⟨r,i,j,k,l,h,_⟩
      unfold normal at h
      let s : Int := a + (b:Int) + c + d
      refine ⟨((a:Int)+s)/5, ((b:Int)+s)/5, ((c:Int)+s)/5, ((d:Int)+s)/5, ?_⟩
      dsimp only [s]
      omega
  · intro K _ prod cancel φ a b c d t hφ sum pow
    constructor
    · rintro ⟨w, hw, ha, hb, hc, hd, _⟩
      have hw0 : w = 0 := by
        by_contra hn
        have ea : a = 1 := cancel a 1 w hn (by grind)
        have eb : b = 1 := cancel b 1 w hn (by grind)
        have ec : c = 1 := cancel c 1 w hn (by grind)
        have ed : d = 1 := cancel d 1 w hn (by grind)
        apply hφ
        have ht : t^5 = 1 := by grind
        have e : φ*t = -5 := by grind
        calc
          φ^5 = φ^5 * t^5 := by grind
          _ = (φ*t)^5 := by grind
          _ = _ := by rw [e]
      subst w
      constructor
      · have ht : t*t*t*t*t = 0 := by
          rw [← hw0, ← pow, Lean.Grind.Semiring.pow_succ, Lean.Grind.Semiring.pow_succ,
            Lean.Grind.Semiring.pow_succ, Lean.Grind.Semiring.pow_succ,
            Lean.Grind.Semiring.pow_one]
        simp only [prod] at ht
        grind
      · rw [hw0] at ha hb hc hd
        simp only [prod] at ha hb hc hd
        unfold twoZero
        grind
    · rintro ⟨rfl,h⟩
      refine ⟨0, ?_⟩
      unfold twoZero at h
      grind
