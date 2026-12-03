import OMAStatements.S_mo_445103
import Mathlib

/-!
For a fixed finite set `s`, the coordinate `(g x).val s` is the identity for every `x` outside
`s`, hence for all but finitely many `x`: each coordinate converges to the identity along the
cofinite filter, which is convergence in the inverse limit. If a continuous map to a discrete
group sent the identity to `1` and every `g x` to `h`, then `φ (g x)` would be `1` for all but
finitely many `x`, hence for some `x` since the index set is infinite, and `h = 1`.
-/

open Filter Topology in
theorem OMA.solution : type_of% @OMA.S_mo_445103.main := by
  intro X _ P _ _ r g hg e
  have h1 : Tendsto g cofinite (𝓝 e) := by
    rw [tendsto_subtype_rng, tendsto_pi_nhds]
    intro s
    have hmem : {x : X | x ∉ s} ∈ (cofinite : Filter X) := by
      have hset : {x : X | x ∉ s} = (↑s : Set X)ᶜ := rfl
      rw [hset]
      exact s.finite_toSet.compl_mem_cofinite
    have hev : (fun _ : X => (1 : P s)) =ᶠ[cofinite] fun x => (g x).val s := by
      filter_upwards [hmem] with x hx
      exact (hg x s hx).symm
    exact tendsto_const_nhds.congr' hev
  refine ⟨h1, ?_⟩
  intro H _ _ _ h hh
  rintro ⟨φ, hφ, hφe, hφg⟩
  have h2 : Tendsto (fun x => φ (g x)) cofinite (𝓝 (φ e)) := (hφ.tendsto e).comp h1
  rw [hφe] at h2
  have h3 : ∀ᶠ x in cofinite, φ (g x) ∈ ({1} : Set H) :=
    h2 ((isOpen_discrete ({1} : Set H)).mem_nhds rfl)
  obtain ⟨x, hx⟩ := h3.exists
  rw [hφg x] at hx
  exact hh hx
