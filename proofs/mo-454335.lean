import OMAStatements.S_mo_454335
import Mathlib

/-!
Johnson–Wong. If X is invariant under endomorphisms of I, extend a map A → X ⊆ I to an
endomorphism of I by injectivity and restrict it to X. Conversely, given φ : I → I, let
A = {x ∈ X | φ x ∈ X}; extend φ restricted to A to an endomorphism f0 of X and then to
ψ : I → I. If ψ x ≠ φ x for some x in X, essentiality gives r with r • (ψ x - φ x) nonzero
in X; then φ (r • x) ∈ X, so r • x ∈ A and ψ, φ agree at r • x, a contradiction. Hence
φ = ψ on X and φ X = ψ X ⊆ X.
-/

theorem OMA.solution : type_of% @OMA.S_mo_454335.main := by
  intro R _ I _ _ _ X hess
  constructor
  · intro hq φ
    obtain ⟨f0, hf0⟩ := hq ((X.comap φ).comap X.subtype)
      ((φ.comp (X.subtype.comp ((X.comap φ).comap X.subtype).subtype)).codRestrict X
        (fun a => a.2))
    obtain ⟨ψ, hψ⟩ := Module.Injective.out (R := R) (Q := I) X.subtype
      (Submodule.injective_subtype X) (X.subtype.comp f0)
    have hψX : ∀ (x : I) (hx : x ∈ X), ψ x = (f0 ⟨x, hx⟩ : I) := fun x hx => hψ ⟨x, hx⟩
    have key : ∀ x ∈ X, ψ x - φ x ∈ X → ψ x = φ x := by
      intro x hx hy
      have hφ : φ x ∈ X := by
        have h1 : ψ x ∈ X := by
          rw [hψX x hx]
          exact (f0 ⟨x, hx⟩).2
        have h2 := X.sub_mem h1 hy
        rwa [sub_sub_cancel] at h2
      have hmem : (⟨x, hx⟩ : X) ∈ (X.comap φ).comap X.subtype := hφ
      have h3 := hf0 ⟨⟨x, hx⟩, hmem⟩
      rw [hψX x hx]
      exact congrArg Subtype.val h3
    have hall : ∀ x ∈ X, ψ x = φ x := by
      intro x hx
      by_contra hne
      have hy0 : ψ x - φ x ≠ 0 := sub_ne_zero.mpr hne
      have hN : Submodule.span R {ψ x - φ x} ≠ ⊥ := by
        rw [Ne, Submodule.span_singleton_eq_bot]
        exact hy0
      have hmeet := hess _ hN
      obtain ⟨z, hz, hz0⟩ := (Submodule.ne_bot_iff _).mp hmeet
      obtain ⟨hz1, hzX⟩ := Submodule.mem_inf.mp hz
      obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.mp hz1
      apply hz0
      have hk := key (r • x) (X.smul_mem r hx) (by
        rw [LinearMap.map_smul, LinearMap.map_smul, ← smul_sub]
        exact hzX)
      rw [smul_sub, ← LinearMap.map_smul ψ r x, ← LinearMap.map_smul φ r x, hk, sub_self]
    intro y hy
    obtain ⟨x, hx, rfl⟩ := Submodule.mem_map.mp hy
    rw [← hall x hx, hψX x hx]
    exact (f0 ⟨x, hx⟩).2
  · intro hinv A h
    obtain ⟨φ, hφ⟩ := Module.Injective.out (R := R) (Q := I) (X.subtype.comp A.subtype)
      ((Submodule.injective_subtype X).comp (Submodule.injective_subtype A))
      (X.subtype.comp h)
    exact ⟨(φ.comp X.subtype).codRestrict X
      (fun x => hinv φ (Submodule.mem_map_of_mem x.2)), fun a => Subtype.ext (hφ a)⟩
