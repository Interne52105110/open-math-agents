import OMAStatements.S_mo_413581
import Mathlib

/-!
The presented group maps onto an infinite group of affine maps of the Eisenstein lattice
`Z[ζ] = Z^2` (`ζ` a primitive 6th root of unity, `ζ^2 = ζ - 1`): `σ₁ ↦ (z ↦ ζ z)` and
`σ₂ ↦ (z ↦ ζ z + 1)`. In coordinates these are `(x, y) ↦ (-y, x + y)` and
`(x, y) ↦ (1 - y, x + y)`; they satisfy the braid relation and have order 6, while
`σ₁⁻¹ σ₂` goes to the translation `(x, y) ↦ (x + 1, y - 1)` of infinite order. If the monoid
algebra were finite dimensional, its basis (the group) would be finite, so `σ₁⁻¹ σ₂` would have
finite order, which is impossible.
-/

theorem OMA.solution : type_of% @OMA.S_mo_413581.main := by
  intro k _ hfin
  obtain ⟨a, b, ha, hb⟩ : ∃ a b : Equiv.Perm (ℤ × ℤ),
      (∀ x y : ℤ, a (x, y) = (-y, x + y)) ∧ (∀ x y : ℤ, b (x, y) = (1 - y, x + y)) := by
    refine ⟨⟨fun p => (-p.2, p.1 + p.2), fun p => (p.1 + p.2, -p.1), ?_, ?_⟩,
      ⟨fun p => (1 - p.2, p.1 + p.2), fun p => (p.1 + p.2 - 1, 1 - p.1), ?_, ?_⟩,
      fun x y => rfl, fun x y => rfl⟩
    · rintro ⟨x, y⟩
      show (-y + (x + y), -(-y)) = (x, y)
      rw [Prod.mk.injEq]
      constructor <;> ring
    · rintro ⟨x, y⟩
      show (-(-x), x + y + -x) = (x, y)
      rw [Prod.mk.injEq]
      constructor <;> ring
    · rintro ⟨x, y⟩
      show (1 - y + (x + y) - 1, 1 - (1 - y)) = (x, y)
      rw [Prod.mk.injEq]
      constructor <;> ring
    · rintro ⟨x, y⟩
      show (1 - (1 - x), x + y - 1 + (1 - x)) = (x, y)
      rw [Prod.mk.injEq]
      constructor <;> ring
  have h6 : ∀ g : Equiv.Perm (ℤ × ℤ), g ^ 6 = g * g * g * g * g * g := fun g => by
    rw [show (6 : ℕ) = 1 + 1 + 1 + 1 + 1 + 1 from rfl]
    simp only [pow_add, pow_one]
  have hbraid : a * b * a = b * a * b := by
    refine Equiv.ext fun ⟨x, y⟩ => ?_
    simp only [Equiv.Perm.mul_apply, ha, hb, Prod.mk.injEq]
    constructor <;> ring
  have ha6 : a ^ 6 = 1 := by
    refine Equiv.ext fun ⟨x, y⟩ => ?_
    simp only [h6, Equiv.Perm.mul_apply, Equiv.Perm.one_apply, ha, Prod.mk.injEq]
    constructor <;> ring
  have hb6 : b ^ 6 = 1 := by
    refine Equiv.ext fun ⟨x, y⟩ => ?_
    simp only [h6, Equiv.Perm.mul_apply, Equiv.Perm.one_apply, hb, Prod.mk.injEq]
    constructor <;> ring
  obtain ⟨f, hf0, hf1⟩ : ∃ f : Fin 2 → Equiv.Perm (ℤ × ℤ), f 0 = a ∧ f 1 = b :=
    ⟨![a, b], rfl, rfl⟩
  have hrel : ∀ r ∈ OMA.S_mo_413581.rels, FreeGroup.lift f r = 1 := by
    intro r hr
    simp only [OMA.S_mo_413581.rels, Set.mem_insert_iff, Set.mem_singleton_iff] at hr
    rcases hr with rfl | rfl | rfl
    · simp only [map_mul, map_inv, FreeGroup.lift_apply_of, hf0, hf1]
      rw [hbraid]
      exact mul_inv_cancel _
    · simp only [map_pow, FreeGroup.lift_apply_of, hf0]
      exact ha6
    · simp only [map_pow, FreeGroup.lift_apply_of, hf1]
      exact hb6
  have hF : Finite (PresentedGroup OMA.S_mo_413581.rels) :=
    (MonoidAlgebra.basis (PresentedGroup OMA.S_mo_413581.rels) k).linearIndependent.finite_of_isNoetherian
  obtain ⟨n, hn, hgn⟩ := (isOfFinOrder_of_finite
    ((PresentedGroup.of (rels := OMA.S_mo_413581.rels) 0)⁻¹ * PresentedGroup.of 1)).exists_pow_eq_one
  have hc : ∀ x y : ℤ, (a⁻¹ * b) (x, y) = (x + 1, y - 1) := by
    intro x y
    rw [Equiv.Perm.mul_apply, hb, Equiv.Perm.inv_eq_iff_eq, ha, Prod.mk.injEq]
    constructor <;> ring
  have hpow : ∀ m : ℕ, ((a⁻¹ * b) ^ m) (0, 0) = ((m : ℤ), -(m : ℤ)) := by
    intro m
    induction m with
    | zero =>
      rw [pow_zero, Equiv.Perm.one_apply, Prod.mk.injEq]
      exact ⟨by norm_num, by norm_num⟩
    | succ m ih =>
      rw [pow_succ', Equiv.Perm.mul_apply, ih, hc, Nat.cast_add, Nat.cast_one, Prod.mk.injEq]
      constructor <;> ring
  have h1 := congrArg (PresentedGroup.toGroup hrel) hgn
  rw [map_pow, map_mul, map_inv, PresentedGroup.toGroup.of, PresentedGroup.toGroup.of, hf0, hf1,
    map_one] at h1
  have h2 := hpow n
  rw [h1, Equiv.Perm.one_apply, Prod.mk.injEq] at h2
  have h3 := h2.1
  omega
