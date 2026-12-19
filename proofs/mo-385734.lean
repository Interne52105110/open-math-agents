import OMAStatements.S_mo_385734
import Mathlib

/-!
Use the parameter 3 plus the square root of two. Reduction modulo seven
separates it from its conjugate. Squaring the level gives the required inclusion.
-/

open OMA.S_mo_385734 in
theorem OMA.solution : type_of% @OMA.S_mo_385734.main := by
  intro Curve overQ genus maps leg isog weak compact X make trans toCurve level iso integral
  let t : R := (3,1)
  have ht : valid t := by unfold valid t; decide
  have hb : valid (bar t) := by unfold valid t; decide
  obtain ⟨X,hQ,hX,hg⟩ := make t ht hb
    ⟨some t,by unfold branch t; decide,by unfold branch t; decide⟩
    ⟨some (bar t),by unfold branch t; decide,by unfold branch t; decide⟩
    [none,some (0,0),some (1,0),some t,some (bar t)] (by unfold t; decide)
    (by intro x; simp only [branch,List.mem_cons,List.not_mem_nil]; tauto)
  simp only [List.length_cons,List.length_nil] at hg
  have g : genus X = 2 := by omega
  refine ⟨X,hQ,g,?_⟩
  intro G hG hweak
  have mp := toCurve G X hG g.ge hweak
  obtain ⟨n,hn,sub⟩ := hG
  have pos := mul_pos hn hn
  have ml := level G n (n*n) ⟨n,hn,sub⟩ hn pos (by
    rintro A ⟨a,b,c,d,rfl⟩
    refine ⟨(1+n*(n*a),n*b,n*c,1+n*(n*d)),sub _ ⟨n*a,b,c,n*d,rfl⟩,?_⟩
    simp only [diagLeft,diagRight,mul_assoc])
  have hi := iso _ t pos ht (trans _ _ _ ml (trans _ _ _ mp hX))
  have ok : integralAt (bar t) := by
    refine ⟨num (bar t),den (bar t),?_,?_⟩
    · unfold t; decide
    · unfold t; decide
  obtain ⟨⟨a,b⟩,⟨c,d⟩,eq,ne⟩ := (integral _ _ ht hb hi).mpr ok
  have hN : num t = (532224, 375040) := by unfold t; decide +kernel
  have hD : den t = (114, 80) := by unfold t; decide +kernel
  rw [hN, hD] at eq
  simp only [mul, Prod.mk.injEq] at eq
  obtain ⟨e1, e2⟩ := eq
  dsimp only at ne
  omega
