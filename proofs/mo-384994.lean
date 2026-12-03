import OMAStatements.S_mo_384994
import Mathlib

/-!
A scheme is quasi-sober, so the irreducible component `Z` (closed and irreducible) has a generic
point `x`. For any generic point `x` of `Z`, continuity gives
`closure (f '' Z) = closure {f x}`: the image of `closure {x}` lies in `closure {f x}`, and `f x`
lies in `f '' Z`. Hence `closure (f '' Z)` equals a component `W` exactly when `f x` is a generic
point of `W`.
-/

theorem OMA.solution : type_of% @OMA.S_mo_384994.main := by
  intro X S f Z hZ
  have hcl : ∀ x : X, IsGenericPoint x Z → closure (f '' Z) = closure {f x} := by
    intro x hx
    apply subset_antisymm
    · apply closure_minimal _ isClosed_closure
      rw [← hx.def]
      refine (image_closure_subset_closure_image f.continuous).trans ?_
      rw [Set.image_singleton]
    · apply closure_mono
      rw [Set.singleton_subset_iff]
      exact ⟨x, hx.mem, rfl⟩
  constructor
  · rintro ⟨W, hW, hWeq⟩
    obtain ⟨x, hx⟩ := QuasiSober.sober hZ.1 (isClosed_of_mem_irreducibleComponents Z hZ)
    refine ⟨x, W, hx, hW, ?_⟩
    show closure {f x} = W
    rw [← hcl x hx, hWeq]
  · rintro ⟨x, W, hx, hW, hfx⟩
    refine ⟨W, hW, ?_⟩
    rw [hcl x hx]
    exact hfx
