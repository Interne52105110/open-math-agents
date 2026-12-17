import OMAStatements.S_mo_184333
import Mathlib

/-!
The vacuum relation identifies annihilation on the created range with
the inner product. Nondegeneracy gives injectivity and uniqueness.
Transport operators through this identification and use the product rule.
-/

open OMA.S_mo_184333 in
theorem OMA.solution : type_of% @OMA.S_mo_184333.main := by
  intro V _ _ C A Ω hΩ hv hac
  let T := createPlus C Ω
  have act (f g : Pauli) : A (f, 0) (T g) = inner ℂ (L f) (L g) • Ω := by
    change A (f, 0) (C (g, 0) Ω) = _
    simpa [hv, pairing] using hac (f, 0) (g, 0) Ω
  have sep (u v : Pauli) (h : ∀ f : Pauli, A (f, 0) (T u) = A (f, 0) (T v)) :
      u = v := by
    have e := h (u-v)
    rw [act, act, ← sub_eq_zero, ← sub_smul, ← inner_sub_right, ← map_sub] at e
    have ez := inner_self_eq_zero.mp ((smul_eq_zero.mp e).resolve_right hΩ)
    rw [map_sub, sub_eq_zero] at ez
    exact SchwartzMap.injective_toLp 2 (MeasureTheory.volume : MeasureTheory.Measure Space) ez
  have inj : Function.Injective T := fun u v h => sep u v (fun _ => by rw [h])
  let E := LinearEquiv.ofInjective T inj
  have unique (B : Module.End ℂ Pauli) (D : Module.End ℂ (LinearMap.range T))
      (h : represents A Ω T B D) (g : Pauli) : D (E g) = E (B g) := by
    obtain ⟨u, hu⟩ := E.surjective (D (E g))
    rw [← hu]
    apply congrArg E
    apply sep
    intro f
    change A (f, 0) (E u).val = _
    rw [hu, act]
    exact h f g
  refine ⟨inj, ?_, ?_⟩
  · intro B
    refine ⟨E.toLinearMap.comp (B.comp E.symm.toLinearMap), ?_, ?_⟩
    · intro f g
      change A (f, 0) (E (B (E.symm (E g)))).val = _
      rw [E.symm_apply_apply]
      exact act f (B g)
    · intro D h
      apply LinearMap.ext
      intro v
      obtain ⟨g, rfl⟩ := E.surjective v
      change D (E g) = E (B (E.symm (E g)))
      rw [E.symm_apply_apply, unique B D h]
  intro i j X P hx hp v
  obtain ⟨g, rfl⟩ := E.surjective v
  rw [unique _ _ hp, unique _ _ hx, unique _ _ hx, unique _ _ hp, ← map_sub]
  have pos (f : Pauli) (x : Space) : position i f x = coord i x • f x :=
    SchwartzMap.smulLeftCLM_apply_apply (by fun_prop) f x
  let u : Space := Pi.single j (1 : ℝ)
  have mom (f : Pauli) (x : Space) : momentum j f x = -(fderiv ℝ f x u) := by
    rfl
  have comm : position i (momentum j g) - momentum j (position i g) =
      if i = j then g else 0 := by
    apply SchwartzMap.ext
    intro x
    have he : ⇑(position i g) = ⇑(coord i) • ⇑g := funext (pos g)
    rw [sub_apply, pos, mom, mom, he,
      ((coord i).hasFDerivAt.smul (g.differentiable x).hasFDerivAt).fderiv]
    by_cases h : i = j
    · subst i
      simp [coord, u]
    · simp [coord, u, h]
  rw [comm, apply_ite E, map_zero]
