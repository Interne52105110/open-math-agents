import OMAStatements.S_mo_357689
import Mathlib

/-!
The polynomials of total degree at most `d` form the span of the monomials of degree at most `d`,
so the span in the statement is the image of that submodule under the jet map. The prescribed
values are all attained by polynomials of degree at most `d` exactly when this image is the whole
space of values, and a subspace of the `m`-dimensional space of values is the whole space
exactly when its dimension is `m`.
-/

open MvPolynomial in
theorem OMA.solution : type_of% @OMA.S_mo_357689.main := by
  intro K _ n m d orders points
  have hS : Submodule.span K
      ((fun a : Fin n →₀ ℕ => OMA.S_mo_357689.jet orders points (monomial a 1)) ''
        {a | a.sum (fun _ e => e) ≤ d}) =
      (restrictTotalDegree (Fin n) K d).map (OMA.S_mo_357689.jet orders points) := by
    rw [restrictTotalDegree, restrictSupport_eq_span, Submodule.map_span, Set.image_image]
  rw [hS]
  constructor
  · intro h
    have htop : (restrictTotalDegree (Fin n) K d).map (OMA.S_mo_357689.jet orders points) = ⊤ := by
      rw [eq_top_iff]
      intro v _
      obtain ⟨p, hp, hv⟩ := h v
      exact ⟨p, (mem_restrictTotalDegree _ _ _).mpr hp, hv⟩
    rw [htop, finrank_top, Module.finrank_fin_fun]
  · intro h values
    have htop : (restrictTotalDegree (Fin n) K d).map (OMA.S_mo_357689.jet orders points) = ⊤ := by
      apply Submodule.eq_top_of_finrank_eq
      rw [h, Module.finrank_fin_fun]
    have hv : values ∈
        (restrictTotalDegree (Fin n) K d).map (OMA.S_mo_357689.jet orders points) := by
      rw [htop]
      exact Submodule.mem_top
    obtain ⟨p, hp, hpv⟩ := hv
    exact ⟨p, (mem_restrictTotalDegree _ _ _).mp hp, hpv⟩
