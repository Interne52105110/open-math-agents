import OMAStatements.S_mo_326981
import Mathlib

/-!
The coordinate equivalence gives a bijection. Continuity would make the
natural numbers compact. Pair indices to combine countably many covers.
-/

open OMA.S_mo_326981 in
theorem OMA.solution : type_of% @OMA.S_mo_326981.main := by
  have bij : Function.Bijective pawlikowski := by
    constructor
    · intro x y h
      exact funext fun i => onePointNatEquiv.injective (congrFun h i)
    · intro y
      exact ⟨fun i => onePointNatEquiv.symm (y i), funext fun i =>
        onePointNatEquiv.apply_symm_apply _⟩
  refine ⟨bij, ?_, ?_, ?_, ?_⟩
  · intro h
    have hc : Continuous onePointNatEquiv :=
      (continuous_apply 0).comp (h.comp
        (continuous_pi fun _ : ℕ => continuous_id : Continuous
          (fun x : OnePoint ℕ => fun _ : ℕ => x)))
    have hk : IsCompact (Set.univ : Set ℕ) := by
      rw [← onePointNatEquiv.surjective.range_eq]
      exact isCompact_range hc
    exact Set.infinite_univ hk.finite_of_discrete
  · rintro X Y h ⟨C, hC, hc⟩
    exact ⟨C, h.trans hC, hc⟩
  · intro U h
    unfold sigmaContIdeal at h
    change ∀ k, ∃ C : ℕ → Set (ℕ → OnePoint ℕ),
      U k ⊆ ⋃ n, C n ∧ ∀ n, Continuous (fun p : C n => pawlikowski p.val) at h
    choose C hC hc using h
    let e := Nat.pairEquiv
    refine ⟨fun i => C (e.symm i).1 (e.symm i).2, ?_, fun _ => hc _ _⟩
    intro x hx
    obtain ⟨k, hk⟩ := Set.mem_iUnion.mp hx
    obtain ⟨n, hn⟩ := Set.mem_iUnion.mp (hC k hk)
    exact Set.mem_iUnion.mpr ⟨e (k, n), by simpa only [e.symm_apply_apply] using hn⟩
  · intro X h
    obtain ⟨f, hf⟩ := Set.countable_iff_exists_subset_range.mp h
    refine ⟨fun n => {f n}, ?_, ?_⟩
    · intro x hx
      obtain ⟨n, rfl⟩ := hf hx
      exact Set.mem_iUnion.mpr ⟨n, rfl⟩
    · intro n
      have he : (fun p : ({f n} : Set (ℕ → OnePoint ℕ)) => pawlikowski p.val) =
          fun _ => pawlikowski (f n) := funext fun p => congrArg pawlikowski p.property
      rw [he]
      exact continuous_const
