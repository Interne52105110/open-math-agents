import OMAStatements.S_mo_229283
import Mathlib

/-!
Write C for the span of the lifts and I = (x). The spanning hypothesis gives I • P ⊔ C = P, so the
finite module Q = P ⧸ C satisfies Q = I • Q. By Nakayama there is r with r - 1 ∈ I and r • Q = 0;
r ≠ 0 since x is not a unit, so r • p ∈ C for every p. Saturation of C, or an injective map of Q into
a free module (which has no torsion over the domain R), then forces p ∈ C for every p.
-/

theorem OMA.solution : type_of% @OMA.S_mo_229283.main := by
  intro R P _ _ _ _ _ _ _ x m u hx hspan C
  have hmap : Submodule.map (Ideal.span {x} • (⊤ : Submodule R P)).mkQ C = ⊤ := by
    rw [← hspan]
    show Submodule.map _ (Submodule.span R (Set.range u)) = _
    rw [Submodule.map_span, ← Set.range_comp]
    rfl
  have hsup : Ideal.span {x} • (⊤ : Submodule R P) ⊔ C = ⊤ := (Submodule.map_mkQ_eq_top _ _).mp hmap
  have hle : (⊤ : Submodule R (P ⧸ C)) ≤ Ideal.span {x} • ⊤ := by
    intro q _
    obtain ⟨p, rfl⟩ := C.mkQ_surjective q
    have hp : p ∈ Ideal.span {x} • (⊤ : Submodule R P) ⊔ C := by
      rw [hsup]
      exact Submodule.mem_top
    obtain ⟨y, hy, z, hz, rfl⟩ := Submodule.mem_sup.mp hp
    rw [map_add, Submodule.mkQ_apply C z, (Submodule.Quotient.mk_eq_zero C).mpr hz, add_zero]
    rw [← C.range_mkQ, ← Submodule.map_top, ← Submodule.map_smul'']
    exact Submodule.mem_map_of_mem hy
  obtain ⟨r, hr1, hr⟩ := Submodule.exists_sub_one_mem_and_smul_eq_zero_of_fg_of_le_smul
    (Ideal.span {x}) (⊤ : Submodule R (P ⧸ C)) Module.Finite.fg_top hle
  have hr0 : r ≠ 0 := by
    intro h0
    rw [h0, zero_sub, Ideal.mem_span_singleton, dvd_neg] at hr1
    exact hx.not_isUnit (isUnit_of_dvd_one hr1)
  have key : ∀ p : P, r • p ∈ C := by
    intro p
    have h := hr (C.mkQ p) Submodule.mem_top
    rwa [← map_smul, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at h
  have sat_imp : (∀ (s : R) (p : P), s ≠ 0 → s • p ∈ C → p ∈ C) → C = ⊤ := fun h =>
    eq_top_iff.mpr fun p _ => h r p hr0 (key p)
  refine ⟨⟨fun hC s p _ _ => by rw [hC]; exact Submodule.mem_top, sat_imp⟩,
    ⟨fun hC => ⟨Unit, 0, fun a b _ => ?_⟩, fun ⟨ι, f, hf⟩ => sat_imp fun s p hs hsp => ?_⟩⟩
  · obtain ⟨a, rfl⟩ := C.mkQ_surjective a
    obtain ⟨b, rfl⟩ := C.mkQ_surjective b
    rw [Submodule.mkQ_apply, Submodule.mkQ_apply, Submodule.Quotient.eq, hC]
    exact Submodule.mem_top
  · have h1 : s • C.mkQ p = 0 := by
      rw [← map_smul, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
      exact hsp
    have h2 : s • f (C.mkQ p) = 0 := by rw [← map_smul, h1, map_zero]
    have h3 : f (C.mkQ p) = 0 := (smul_eq_zero.mp h2).resolve_left hs
    have h4 : C.mkQ p = 0 := hf (h3.trans (map_zero f).symm)
    rwa [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at h4
