import OMAStatements.S_mo_310657
import Mathlib

/-!
Check the matrix entries directly and expand the quadratic form as squares.
For the image criterion recover the coordinate sum from the quotient by 35.
-/

open OMA.S_mo_310657 in
theorem OMA.solution : type_of% @OMA.S_mo_310657.main := by
  refine ⟨by decide, ?_, ?_, ⟨?_, ?_⟩, ⟨rfl, ?_⟩, ?_⟩
  · intro i j
    cases i <;> cases j <;> decide
  · rintro ⟨a,b,c,d,e,f⟩
    have eq : quad71 (a,b,c,d,e,f) =
        a*a + b*b + c*c + d*d + e*e + 2*(f*f) +
        3*((a+b+c+d+e+f)*(a+b+c+d+e+f)) := by
      change a*(4*(a)+3*(b)+3*(c)+3*(d)+3*(e)+3*(f))+
        b*(3*(a)+4*(b)+3*(c)+3*(d)+3*(e)+3*(f))+
        c*(3*(a)+3*(b)+4*(c)+3*(d)+3*(e)+3*(f))+
        d*(3*(a)+3*(b)+3*(c)+4*(d)+3*(e)+3*(f))+
        e*(3*(a)+3*(b)+3*(c)+3*(d)+4*(e)+3*(f))+
        f*(3*(a)+3*(b)+3*(c)+3*(d)+3*(e)+5*(f)) = _
      ring
    refine ⟨eq, ?_⟩
    rw [eq]
    have ha := mul_self_nonneg a
    have hb := mul_self_nonneg b
    have hc := mul_self_nonneg c
    have hd := mul_self_nonneg d
    have he := mul_self_nonneg e
    have hf := mul_self_nonneg f
    have hs := mul_self_nonneg (a+b+c+d+e+f)
    refine ⟨by omega, ?_, ?_⟩
    · intro h
      simp only [Prod.mk.injEq]
      repeat' apply And.intro
      all_goals exact mul_self_eq_zero.mp (by omega)
    · intro h
      simp only [Prod.mk.injEq] at h
      rcases h with ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩
      decide
  · intro i j
    cases i <;> cases j <;> decide
  · intro i j
    cases i <;> cases j <;> decide
  · rintro ⟨a,b,c,d,e,f⟩
    constructor
    · rintro ⟨⟨u,v,w,x,y,z⟩, h⟩
      refine ⟨u+v+w+x+y+z, ?_⟩
      change (4*(u)+3*(v)+3*(w)+3*(x)+3*(y)+3*(z),
        3*(u)+4*(v)+3*(w)+3*(x)+3*(y)+3*(z),
        3*(u)+3*(v)+4*(w)+3*(x)+3*(y)+3*(z),
        3*(u)+3*(v)+3*(w)+4*(x)+3*(y)+3*(z),
        3*(u)+3*(v)+3*(w)+3*(x)+4*(y)+3*(z),
        3*(u)+3*(v)+3*(w)+3*(x)+3*(y)+5*(z)) = (a,b,c,d,e,f) at h
      simp only [Prod.mk.injEq] at h
      unfold phi71
      dsimp
      omega
    · rintro ⟨k, hk⟩
      refine ⟨(a-3*k,b-3*k,c-3*k,d-3*k,e-3*k,16*k-(a+b+c+d+e)), ?_⟩
      simp only [phi71] at hk
      change (4*(a-3*k)+3*(b-3*k)+3*(c-3*k)+3*(d-3*k)+3*(e-3*k)+3*(16*k-(a+b+c+d+e)),
        3*(a-3*k)+4*(b-3*k)+3*(c-3*k)+3*(d-3*k)+3*(e-3*k)+3*(16*k-(a+b+c+d+e)),
        3*(a-3*k)+3*(b-3*k)+4*(c-3*k)+3*(d-3*k)+3*(e-3*k)+3*(16*k-(a+b+c+d+e)),
        3*(a-3*k)+3*(b-3*k)+3*(c-3*k)+4*(d-3*k)+3*(e-3*k)+3*(16*k-(a+b+c+d+e)),
        3*(a-3*k)+3*(b-3*k)+3*(c-3*k)+3*(d-3*k)+4*(e-3*k)+3*(16*k-(a+b+c+d+e)),
        3*(a-3*k)+3*(b-3*k)+3*(c-3*k)+3*(d-3*k)+3*(e-3*k)+5*(16*k-(a+b+c+d+e))) = (a,b,c,d,e,f)
      simp only [Prod.mk.injEq]
      omega
  · intro i v
    cases i <;> rfl
