import OMAStatements.S_mo_333880
import Mathlib

/-!
Membership in the weight space is membership in every eigenspace. The weight space splits
along `E ⊕ O`: if `x = e + o` is a weight vector, then `ρ h e - μ h • e ∈ E` equals
`-(ρ h o - μ h • o) ∈ O`, hence vanishes. The parity operator is the difference of the two
projections; its trace is `dim U - dim D` by cyclicity of the trace, and the supertrace kills
the (anti)commutators again by cyclicity.
-/

theorem OMA.solution : type_of% @OMA.S_mo_333880.main := by
  intro H V _ _ _ _ E O ρ μ hEO hE hO W U D
  have hmem : ∀ x, x ∈ W ↔ ∀ h, ρ h x = μ h • x := by
    intro x
    simp only [W, OMA.S_mo_333880.weight, Submodule.mem_iInf, Module.End.mem_eigenspace_iff]
  have hUD : IsCompl U D := by
    constructor
    · rw [Submodule.disjoint_def]
      intro x hxU hxD
      exact Subtype.ext (Submodule.disjoint_def.1 hEO.disjoint _ hxU hxD)
    · rw [codisjoint_iff, eq_top_iff]
      intro x _
      obtain ⟨e, he, o, ho, heo⟩ :=
        Submodule.mem_sup.1 (show (x : V) ∈ E ⊔ O by rw [hEO.sup_eq_top]; trivial)
      have hx := (hmem x).1 x.2
      have heW : e ∈ W := (hmem e).2 fun h => by
        have h1 : ρ h e - μ h • e ∈ E := E.sub_mem (hE h e he) (E.smul_mem _ he)
        have h2 : ρ h o - μ h • o ∈ O := O.sub_mem (hO h o ho) (O.smul_mem _ ho)
        have h3 : ρ h e - μ h • e = -(ρ h o - μ h • o) := by
          have := hx h
          rw [← heo, map_add, smul_add] at this
          rw [eq_neg_iff_add_eq_zero, sub_add_sub_comm, this, sub_self]
        have h4 : ρ h e - μ h • e ∈ O := h3 ▸ O.neg_mem h2
        exact sub_eq_zero.1 (Submodule.disjoint_def.1 hEO.disjoint _ h1 h4)
      have hoW : o ∈ W := by
        rw [eq_sub_of_add_eq' heo]
        exact W.sub_mem x.2 heW
      exact Submodule.mem_sup.2 ⟨⟨e, heW⟩, he, ⟨o, hoW⟩, ho, Subtype.ext heo⟩
  refine ⟨hmem, hUD, ?_⟩
  intro hfin
  have htr : ∀ (p q : Submodule ℂ W) (h : IsCompl p q),
      LinearMap.trace ℂ W (p.projection q h) = (Module.finrank ℂ p : ℂ) := by
    intro p q h
    show LinearMap.trace ℂ W (p.subtype ∘ₗ p.projectionOnto q h) = _
    rw [LinearMap.trace_comp_comm', Submodule.projectionOnto_comp_subtype, LinearMap.trace_id]
  refine ⟨U.projection D hUD - D.projection U hUD.symm, ?_, ?_, LinearMap.trace_id ℂ W, ?_, ?_,
    ?_⟩
  · intro x hx
    rw [LinearMap.sub_apply, Submodule.projection_apply_of_mem_left hUD hx,
      Submodule.projection_apply_of_mem_right hUD.symm hx, sub_zero]
  · intro x hx
    rw [LinearMap.sub_apply, Submodule.projection_apply_of_mem_right hUD hx,
      Submodule.projection_apply_of_mem_left hUD.symm hx, zero_sub]
  · simp only [OMA.S_mo_333880.strace, mul_one, map_sub, htr]
  · intro A B hPA
    simp only [OMA.S_mo_333880.strace]
    rw [mul_sub, map_sub, sub_eq_zero, ← mul_assoc, ← mul_assoc,
      LinearMap.trace_mul_comm ℂ (_ * B) A, ← mul_assoc, ← hPA]
  · intro A B hPA
    have hsum := eq_neg_iff_add_eq_zero.1 hPA
    simp only [OMA.S_mo_333880.strace]
    rw [mul_add, map_add, ← mul_assoc, ← mul_assoc,
      LinearMap.trace_mul_comm ℂ (_ * B) A, ← mul_assoc, ← map_add, ← add_mul, hsum, zero_mul,
      map_zero]
