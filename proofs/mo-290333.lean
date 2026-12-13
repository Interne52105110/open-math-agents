import OMAStatements.S_mo_290333
import Mathlib

/-!
Multiplication by the second basis element has equal image and kernel.
Evaluating at the unit recovers coefficients, which must eventually vanish.
-/

open OMA.S_mo_290333 in
theorem OMA.solution : type_of% @OMA.S_mo_290333.main := by
  intro k _ mulL actL d aug HomL
  have im (x : k × k) : x.1 = 0 ↔ ∃ y, d y = x := by
    constructor
    · intro h
      exact ⟨(x.2, 0), Prod.ext h.symm rfl⟩
    · rintro ⟨y, rfl⟩
      rfl
  refine ⟨fun _ => rfl, ?_, fun _ => rfl, im, fun v => ⟨(v, 0), rfl⟩, ?_, ?_⟩
  · intro x
    rw [← im]
    simp [d]
  · intro f x
    have e : d x = mulL (0, 1) x := by simp [d, mulL]
    rw [e, f.2.2]
    exact zero_mul _
  · intro phi
    constructor
    · intro p q h
      apply Polynomial.ext
      intro n
      have e := congrArg (fun f : HomL => f.1 (1, 0)) (congrFun h n)
      simpa [phi] using e
    · intro h
      let f : HomL := ⟨Prod.fst, fun _ _ => rfl, fun _ _ => rfl⟩
      obtain ⟨p, hp⟩ := h (fun _ => f)
      have e := congrArg (fun g : HomL => g.1 (1, 0)) (congrFun hp (p.natDegree + 1))
      simp [phi, f] at e
