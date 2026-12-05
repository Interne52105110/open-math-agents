import OMAStatements.S_mo_299263
import Mathlib

/-!
Let `C = B ⊓ (A ⊓ B)ᗮ` (closed, hence complete) and `f : C → E` the restriction of the
projection onto `Aᗮ`. Then `f` is injective, and its range is `(A ⊔ B) ⊓ Aᗮ`. Moreover
`A ⊔ B` is the preimage of this range under the projection onto `Aᗮ`, so `A ⊔ B` is closed
iff the range of `f` is closed. By the open mapping theorem, the latter holds iff `f` is
antilipschitz, which is the stated lower bound.
-/

theorem OMA.solution : type_of% @OMA.S_mo_299263.main := by
  intro E _ _ _ A B hA hB
  have : CompleteSpace A := hA.completeSpace_coe
  have hABc : IsClosed ((A ⊓ B : Submodule ℂ E) : Set E) := by
    rw [Submodule.coe_inf]
    exact hA.inter hB
  have : CompleteSpace (A ⊓ B : Submodule ℂ E) := hABc.completeSpace_coe
  set C : Submodule ℂ E := B ⊓ (A ⊓ B)ᗮ with hCdef
  have hCc : IsClosed (C : Set E) := by
    rw [hCdef, Submodule.coe_inf]
    exact hB.inter (Submodule.isClosed_orthogonal (A ⊓ B))
  have : CompleteSpace C := hCc.completeSpace_coe
  let f : C →L[ℂ] E := Aᗮ.starProjection ∘L C.subtypeL
  have hf : ∀ x : C, f x = Aᗮ.starProjection (x : E) := fun x => rfl
  have hfinj : Function.Injective f := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    rw [hf, Submodule.starProjection_apply_eq_zero_iff, Submodule.orthogonal_orthogonal] at hx
    have hxB : (x : E) ∈ B := (Submodule.mem_inf.mp x.2).1
    have hxO : (x : E) ∈ (A ⊓ B)ᗮ := (Submodule.mem_inf.mp x.2).2
    have hx3 : (x : E) ∈ (A ⊓ B) ⊓ (A ⊓ B)ᗮ :=
      Submodule.mem_inf.mpr ⟨Submodule.mem_inf.mpr ⟨hx, hxB⟩, hxO⟩
    rw [Submodule.inf_orthogonal_eq_bot, Submodule.mem_bot] at hx3
    exact Submodule.coe_eq_zero.mp hx3
  have hPA : ∀ x : E, Aᗮ.starProjection x = x - A.starProjection x := fun x =>
    Submodule.starProjection_orthogonal_val (K := A) x
  have hmemD : ∀ x ∈ A ⊔ B, Aᗮ.starProjection x ∈ (A ⊔ B) ⊓ Aᗮ := by
    intro x hx
    refine Submodule.mem_inf.mpr ⟨?_, Submodule.starProjection_apply_mem _ _⟩
    rw [hPA]
    exact Submodule.sub_mem _ hx (Submodule.mem_sup_left (Submodule.starProjection_apply_mem _ _))
  have hrange : Set.range f = (((A ⊔ B) ⊓ Aᗮ : Submodule ℂ E) : Set E) := by
    ext y
    constructor
    · rintro ⟨x, rfl⟩
      exact hmemD _ (Submodule.mem_sup_right (Submodule.mem_inf.mp x.2).1)
    · intro hy
      obtain ⟨hy1, hy2⟩ := Submodule.mem_inf.mp hy
      obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.mp hy1
      have hw : (A ⊓ B).starProjection b ∈ A ⊓ B := Submodule.starProjection_apply_mem _ _
      have hxC : b - (A ⊓ B).starProjection b ∈ C :=
        Submodule.mem_inf.mpr ⟨Submodule.sub_mem _ hb (Submodule.mem_inf.mp hw).2,
          Submodule.sub_starProjection_mem_orthogonal (K := A ⊓ B) _⟩
      refine ⟨⟨b - (A ⊓ B).starProjection b, hxC⟩, ?_⟩
      show Aᗮ.starProjection (b - (A ⊓ B).starProjection b) = a + b
      have h0 : ∀ z ∈ A, Aᗮ.starProjection z = 0 := fun z hz =>
        (Submodule.starProjection_apply_eq_zero_iff Aᗮ).mpr (Submodule.le_orthogonal_orthogonal _ hz)
      have hyy : Aᗮ.starProjection (a + b) = a + b := Submodule.starProjection_eq_self_iff.mpr hy2
      rw [map_add, h0 a ha] at hyy
      rw [map_sub, h0 _ (Submodule.mem_inf.mp hw).1, sub_zero, ← hyy, zero_add]
  have hclosed : IsClosed ((A ⊔ B : Submodule ℂ E) : Set E) ↔ IsClosed (Set.range f) := by
    rw [hrange]
    constructor
    · intro h
      rw [Submodule.coe_inf]
      exact h.inter (Submodule.isClosed_orthogonal A)
    · intro h
      have hpre : ((A ⊔ B : Submodule ℂ E) : Set E) =
          Aᗮ.starProjection ⁻¹' (((A ⊔ B) ⊓ Aᗮ : Submodule ℂ E) : Set E) := by
        ext x
        constructor
        · intro hx
          exact hmemD x hx
        · intro hx
          have hx' : Aᗮ.starProjection x ∈ A ⊔ B := (Submodule.mem_inf.mp hx).1
          rw [hPA] at hx'
          have hs := Submodule.add_mem _ hx'
            (Submodule.mem_sup_left (Submodule.starProjection_apply_mem A x))
          rwa [sub_add_cancel] at hs
      rw [hpre]
      exact h.preimage Aᗮ.starProjection.continuous
  rw [hclosed, f.isClosed_range_iff_antilipschitz_of_injective hfinj]
  constructor
  · rintro ⟨K, hK⟩
    refine ⟨(K : ℝ) + 1, by positivity, fun v hvB hvO => ?_⟩
    have h1 := f.bound_of_antilipschitz hK ⟨v, Submodule.mem_inf.mpr ⟨hvB, hvO⟩⟩
    have h2 : ‖v‖ ≤ (K : ℝ) * ‖Aᗮ.starProjection v‖ := h1
    nlinarith [norm_nonneg (Aᗮ.starProjection v)]
  · rintro ⟨c, hc, hb⟩
    refine ⟨c.toNNReal, f.antilipschitz_of_bound fun x => ?_⟩
    rw [Real.coe_toNNReal _ hc.le, hf]
    exact hb x (Submodule.mem_inf.mp x.2).1 (Submodule.mem_inf.mp x.2).2
