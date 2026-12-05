import OMAStatements.S_mo_430232
import Mathlib

/-!
Myhill-Nerode: the language is regular iff it has finitely many left quotients.
The left quotient by `x` is `{y | evalWord y = (evalWord x)⁻¹}`, so the left quotients are the
image of the injective map `g ↦ {y | evalWord y = g⁻¹}` (injective by surjectivity of evalWord),
hence finitely many iff `G` is finite.
-/

theorem OMA.solution : type_of% @OMA.S_mo_430232.main := by
  intro α G _ _ letter hs
  refine Iff.trans Language.isRegular_iff_finite_range_leftQuotient ?_
  have hm : ∀ x y : List α, OMA.S_mo_430232.evalWord letter (x ++ y)
      = OMA.S_mo_430232.evalWord letter x * OMA.S_mo_430232.evalWord letter y := by
    intro x y
    simp [OMA.S_mo_430232.evalWord]
  let f : G → Language α := fun g => {y | OMA.S_mo_430232.evalWord letter y = g⁻¹}
  have hq : ∀ x : List α, Language.leftQuotient
      ({w | OMA.S_mo_430232.evalWord letter w = 1} : Language α) x
      = f (OMA.S_mo_430232.evalWord letter x) := by
    intro x
    ext y
    show OMA.S_mo_430232.evalWord letter (x ++ y) = 1
      ↔ OMA.S_mo_430232.evalWord letter y = (OMA.S_mo_430232.evalWord letter x)⁻¹
    rw [hm, mul_eq_one_iff_inv_eq, eq_comm]
  have hf : Function.Injective f := by
    intro g h e
    obtain ⟨w, hw⟩ := hs g⁻¹
    have h1 : w ∈ f g := hw
    rw [e] at h1
    have h2 : OMA.S_mo_430232.evalWord letter w = h⁻¹ := h1
    exact inv_injective (hw.symm.trans h2)
  have hr : Set.range (Language.leftQuotient
      ({w | OMA.S_mo_430232.evalWord letter w = 1} : Language α)) = Set.range f := by
    ext s
    constructor
    · rintro ⟨x, rfl⟩
      exact ⟨_, (hq x).symm⟩
    · rintro ⟨g, rfl⟩
      obtain ⟨x, hx⟩ := hs g
      exact ⟨x, by rw [hq, hx]⟩
  rw [hr]
  constructor
  · intro h
    have := h.to_subtype
    exact Finite.of_injective_finite_range hf
  · intro _
    exact Set.finite_range f
