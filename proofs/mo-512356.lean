import OMAStatements.S_mo_512356
import Mathlib

/-!
The shifted equations kill all positive coordinates. A pure dual element squares to zero.
-/

open OMA.S_mo_512356 in
theorem OMA.solution : type_of% @OMA.S_mo_512356.main := by
  have classify (A : Type) (z : A) (mul : A → A → A) (p q : Chart A) :
      glue z mul p q ↔ ∃ a, mul a a = z ∧ p = constantChart z a ∧ q = constantChart z a := by
    constructor
    · rintro ⟨_,_,px,qx,qy,py⟩
      have ext (r s : Chart A) (h : ∀ i, r.x i = s.x i) (k : ∀ i, r.y i = s.y i) : r = s := by
        cases r
        cases s
        exact congrArg₂ Chart.mk (funext h) (funext k)
      refine ⟨q.x 0, ?_, ext _ _ px ?_, ext _ _ ?_ qy⟩
      · have h := py 0
        simpa [px] using h
      · intro i
        simpa [constantChart] using py (i+1)
      · intro i
        cases i with
        | zero => rfl
        | succ i => exact qx i
    · rintro ⟨a,ha,rfl,rfl⟩
      have hf : finiteChart z (constantChart z a) := by
        exact ⟨1, fun i hi => by simp [constantChart, show i ≠ 0 by omega]⟩
      exact ⟨hf,hf,fun _ => rfl,fun _ => rfl,fun _ => rfl,fun i => by simp [constantChart, ha]⟩
  refine ⟨classify, ?_⟩
  intro A z u add mul h h1 h2 h3 h4
  refine ⟨constantChart (z,z) (z,u), (classify _ _ _ _ _).mpr ⟨(z,u),?_,rfl,rfl⟩,?_⟩
  · simp [dualMul,h1,h2,h3,h4]
  · simp [constantChart,h]
