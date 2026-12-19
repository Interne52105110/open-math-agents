import OMAStatements.S_mo_136157
import Mathlib

/-!
The span of the orbit of `v` contains `v` and is stable under `T`; by continuity of `T` so is its
closure, which is a closed subspace.

If the only closed invariant subspaces are `⊥` and `⊤`, the closure of the orbit span of a
nonzero `v` contains `v ≠ 0`, hence is `⊤`.

Conversely, if every nonzero vector is cyclic and `P ≠ ⊥` is closed and invariant, take a nonzero
`v ∈ P`: the orbit of `v` stays in `P`, so the closure of its span is contained in `P`, and that
closure is `⊤`.
-/

theorem OMA.solution : type_of% @OMA.S_mo_136157.main := by
  intro H _ _ T
  have hmem : ∀ (v : H) (n : ℕ), (T : H → H)^[n] v ∈ OMA.S_mo_136157.orbitSpan T v :=
    fun v n => Submodule.subset_span ⟨n, rfl⟩
  have hinv : ∀ (v x : H), x ∈ OMA.S_mo_136157.orbitSpan T v →
      T x ∈ OMA.S_mo_136157.orbitSpan T v := by
    intro v x hx
    unfold OMA.S_mo_136157.orbitSpan at hx ⊢
    induction hx using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨n, rfl⟩ := hy
      exact Submodule.subset_span ⟨n + 1, Function.iterate_succ_apply' _ _ _⟩
    | zero =>
      rw [map_zero]
      exact Submodule.zero_mem _
    | add y z _ _ hy hz =>
      rw [map_add]
      exact Submodule.add_mem _ hy hz
    | smul c y _ hy =>
      rw [map_smul]
      exact Submodule.smul_mem _ c hy
  constructor
  · intro h v hv
    have hcl : IsClosed ((OMA.S_mo_136157.orbitSpan T v).topologicalClosure : Set H) :=
      Submodule.isClosed_topologicalClosure _
    have hinv2 : ∀ x ∈ (OMA.S_mo_136157.orbitSpan T v).topologicalClosure,
        T x ∈ (OMA.S_mo_136157.orbitSpan T v).topologicalClosure := by
      intro x hx
      have hx2 : x ∈ closure ((OMA.S_mo_136157.orbitSpan T v : Submodule ℂ H) : Set H) := hx
      exact map_mem_closure T.continuous hx2 (fun y hy => hinv v y hy)
    rcases h _ hcl hinv2 with h0 | h1
    · exfalso
      have hv0 : v ∈ (OMA.S_mo_136157.orbitSpan T v).topologicalClosure :=
        (Submodule.le_topologicalClosure _) (hmem v 0)
      rw [h0, Submodule.mem_bot] at hv0
      exact hv hv0
    · exact h1
  · intro h P hP hPinv
    by_cases hbot : P = ⊥
    · exact Or.inl hbot
    · right
      obtain ⟨v, hvP, hv0⟩ := (Submodule.ne_bot_iff P).mp hbot
      have hit : ∀ n : ℕ, (T : H → H)^[n] v ∈ P := by
        intro n
        induction n with
        | zero => exact hvP
        | succ n ih =>
          rw [Function.iterate_succ_apply']
          exact hPinv _ ih
      have hle : OMA.S_mo_136157.orbitSpan T v ≤ P := by
        unfold OMA.S_mo_136157.orbitSpan
        rw [Submodule.span_le]
        rintro _ ⟨n, rfl⟩
        exact hit n
      have h2 := Submodule.topologicalClosure_minimal _ hle hP
      rw [h v hv0] at h2
      exact top_le_iff.mp h2
