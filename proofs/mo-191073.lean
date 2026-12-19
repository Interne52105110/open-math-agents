import OMAStatements.S_mo_191073
import Mathlib

/-!
Evaluate the discriminant and projective formulas directly.
Projection onto the vector component is invariant under the given translation.
-/

open OMA.S_mo_191073 WeierstrassCurve in
theorem OMA.solution : type_of% @OMA.S_mo_191073.main := by
  have delta (R : Type) [CommRing R] : (modelE R).Δ = 289 := by
    unfold Δ b₂ b₄ b₆ b₈ modelE
    ring
  refine ⟨?_,?_,⟨?_,?_⟩,?_,?_⟩
  · intro R _
    refine ⟨delta R, ?_, ?_, ?_, ?_⟩
    · rw [Projective.equation_iff]
      change (0:R)^2*1+1*0*0*1+0*0*1^2-(0^3+ -4*0^2*1+ -1*0*1^2+0*1^3) = 0
      ring
    · rw [Projective.equation_iff]
      change (1:R)^2*8+1*(-2)*1*8+0*1*8^2-
        ((-2)^3+ -4*(-2)^2*8+ -1*(-2)*8^2+0*8^3) = 0
      ring
    · change ![(0:R), -0-1*0-0*1,1] = ![0,0,1]
      simp
    · change ![(-2:R), -1-1*(-2)-0*8,8] = ![-2,1,8]
      rw [show -(1:R)-1*(-2)-0*8 = 1 by ring]
  · intro K _
    constructor
    · intro c h
      have e : (1:K) = c*0 := congrFun h 2
      simp at e
    · intro hn c h
      have e : (-2:K) = c*0 := congrFun h 0
      simp [hn] at e
  · funext i
    fin_cases i <;> decide
  · rw [delta]
    decide
  · intro A _ P Q
    have e (x y : A) : sameClass (P,Q) (x,0) (y,0) ↔ x = y ∨ (x = y+P ∧ Q = 0) := by
      simp [sameClass, Prod.mk.injEq, eq_comm (a := (0:A))]
    refine ⟨e,fun hp => ⟨?_,?_⟩⟩
    · intro h hq
      exact hp (h P 0 ((e _ _).mpr (Or.inr ⟨(zero_add P).symm,hq⟩)))
    · intro h x y he
      exact ((e x y).mp he).resolve_right (fun k => h k.2)
  · intro R A V _ _ _ _ P Q
    constructor
    · rintro ⟨u,v⟩ h
      refine ⟨v, ?_, ?_⟩
      · rcases h with e|e
        · exact Or.inl (Prod.ext e rfl)
        · exact Or.inr (Prod.ext e (add_zero v).symm)
      · rintro w (e|e)
        · exact (congrArg Prod.snd e).symm
        · exact ((congrArg Prod.snd e).trans (add_zero w)).symm
    · refine ⟨LinearMap.fst R V V, ?_⟩
      rintro v w (e|e)
      · exact (congrArg (fun z => z.2.1) e).symm
      · exact ((congrArg (fun z => z.2.1) e).trans (add_zero w.1)).symm
