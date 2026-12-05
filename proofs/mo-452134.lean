import OMAStatements.S_mo_452134
import Mathlib

/-!
The limit of a functor to `Type` is in bijection with its sections. For each boolean `b` the
family `n ↦ e⁻¹ (s ↦ val b (last s))` is a section, and the sections for `true` and `false`
differ (look at the constant string with value `1`). So the limit point has two distinct
elements and cannot be equivalent to `PUnit`.
-/

theorem OMA.solution : type_of% @OMA.S_mo_452134.main := by
  intro X e r h hnat c hc ⟨E⟩
  have h0 : ∀ i : Fin 2, i = 0 → (PUnit.{1} : Type) = OMA.S_mo_452134.D i := by
    intro i hi
    unfold OMA.S_mo_452134.D
    rw [if_pos hi]
  have h1 : ∀ i : Fin 2, ¬ i = 0 → (Bool : Type) = OMA.S_mo_452134.D i := by
    intro i hi
    unfold OMA.S_mo_452134.D
    rw [if_neg hi]
  let val : Bool → (i : Fin 2) → OMA.S_mo_452134.D i := fun b i =>
    if hi : i = 0 then cast (h0 i hi) PUnit.unit else cast (h1 i hi) b
  have tr : ∀ (b : Bool) (i j : Fin 2) (hij : i = j), hij ▸ val b i = val b j := by
    intro b i j hij
    subst hij
    rfl
  let u : Bool → X.sections := fun b =>
    ⟨fun n => (e n).symm (fun s => val b (OMA.S_mo_452134.last s)), by
      intro m n f
      apply (e n).injective
      funext s
      rw [hnat f, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
      exact tr b _ _ (h f s)⟩
  let φ := CategoryTheory.Limits.Types.isLimitEquivSections hc
  have heq : u true = u false := φ.symm.injective (E.injective (Subsingleton.elim _ _))
  let n₀ : SimplexCategory := SimplexCategory.mk 0
  let s₁ : OMA.S_mo_452134.Str n₀ := OrderHom.const _ 1
  have key : e n₀ ((e n₀).symm (fun s => val true (OMA.S_mo_452134.last s))) s₁ =
      e n₀ ((e n₀).symm (fun s => val false (OMA.S_mo_452134.last s))) s₁ :=
    congrArg (fun w : X.sections => e n₀ (w.1 n₀) s₁) heq
  rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply] at key
  have hne : ¬ (1 : Fin 2) = 0 := by decide
  have key2 : cast (h1 1 hne) true = cast (h1 1 hne) false := key
  exact absurd ((cast_inj _).mp key2) (by decide)
