import OMAStatements.S_mo_378117
import Mathlib

/-!
An alternating form is reflexive, so with nondegeneracy the orthogonal of `L` has dimension
`2n - dim L` and the double orthogonal of `L` is `L`. Part (a) compares dimensions, part (b)
uses the double orthogonal, part (c) transports vectors through the symplectic equivalence.
-/

theorem OMA.solution : type_of% @OMA.S_mo_378117.main := by
  intro V _ _ _ ω h0 hnd n hn L
  have halt : ω.IsAlt := h0
  have hrefl : ω.IsRefl := halt.isRefl
  have hfin := LinearMap.BilinForm.finrank_orthogonal hnd L
  have hle := Submodule.finrank_le L
  refine ⟨⟨fun horth => ⟨fun x hx y hy => ?_, ?_⟩, fun ⟨hiso, hdim⟩ => ?_⟩,
    fun dH X hX => ?_, fun e he => ?_⟩
  · have hy' : y ∈ ω.orthogonal L := by rw [horth]; exact hy
    exact LinearMap.BilinForm.mem_orthogonal_iff.mp hy' x hx
  · rw [horth] at hfin
    omega
  · have hle2 : L ≤ ω.orthogonal L := fun y hy =>
      LinearMap.BilinForm.mem_orthogonal_iff.mpr fun x hx => hiso x hx y hy
    exact (Submodule.eq_of_le_of_finrank_eq hle2 (by omega)).symm
  · have h1 : X ∈ L ↔ ∀ v ∈ ω.orthogonal L, dH v = 0 := by
      constructor
      · intro hXL v hv
        rw [← hX]
        exact LinearMap.BilinForm.mem_orthogonal_iff.mp hv X hXL
      · intro h
        have hoo := LinearMap.BilinForm.orthogonal_orthogonal hnd hrefl L
        have hmem : X ∈ ω.orthogonal (ω.orthogonal L) :=
          LinearMap.BilinForm.mem_orthogonal_iff.mpr fun v hv =>
            hrefl _ _ (by rw [hX]; exact h v hv)
        rwa [hoo] at hmem
    refine ⟨h1, fun horth => ?_⟩
    rw [horth] at h1
    exact h1
  · ext w
    constructor
    · intro hw
      refine Submodule.mem_map.mpr ⟨e.symm w, ?_, e.apply_symm_apply w⟩
      rw [LinearMap.BilinForm.mem_orthogonal_iff]
      intro x hx
      rw [← he x (e.symm w), LinearEquiv.apply_symm_apply]
      exact LinearMap.BilinForm.mem_orthogonal_iff.mp hw (e x) (Submodule.mem_map_of_mem hx)
    · intro hw
      obtain ⟨u, hu, rfl⟩ := Submodule.mem_map.mp hw
      rw [LinearMap.BilinForm.mem_orthogonal_iff]
      intro y hy
      obtain ⟨x, hx, rfl⟩ := Submodule.mem_map.mp hy
      show ω (e x) (e u) = 0
      rw [he]
      exact LinearMap.BilinForm.mem_orthogonal_iff.mp hu x hx
